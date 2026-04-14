/*
 * mm-naive.c - The fastest, least memory-efficient malloc package.
 * 
 * In this naive approach, a block is allocated by simply incrementing
 * the brk pointer.  A block is pure payload. There are no headers or
 * footers.  Blocks are never coalesced or reused. Realloc is
 * implemented directly using mm_malloc and mm_free.
 *
 * NOTE TO STUDENTS: Replace this header comment with your own header
 * comment that gives a high level description of your solution.
 */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);

/*********************************************************
 * NOTE TO STUDENTS: Before you do anything else, please
 * provide your team information in the following struct.
 ********************************************************/
team_t team = {
    /* Team name */
    "ateam",
    /* First member's full name */
    "Harry Bovik",
    /* First member's email address */
    "bovik@cs.cmu.edu",
    /* Second member's full name (leave blank if none) */
    "",
    /* Second member's email address (leave blank if none) */
    ""
};

/* single word (4) or double word (8) alignment */
#define ALIGNMENT 8 // 8 바이트 정렬 맞추기 위해 사용 

/* rounds up to the nearest multiple of ALIGNMENT */
#define ALIGN(size) (((size) + (ALIGNMENT-1)) & ~0x7) // 어떤 크기가 들어와도 가장 가까운 8의 배수로 올림하는 매크로 


#define SIZE_T_SIZE (ALIGN(sizeof(size_t))) // size_t 크기를 8의 배수 맞춤 -> 맨 앞에 저장할 크기 정보 칸 



// 가용 리스트 조작을 위한 기본 상수 및 매크로 정의 
#define WSIZE 4 // 헤더 푸터 크기 4 바이트 
#define DSIZE 8 // 블록 크기 8 바이트 
#define CHUNKSIZE (1<<12) // 힙 한 번 늘릴 때 얼마나 늘릴지 정한 값 

// 헤더와 풋터에는 블록 크기와 할당 여부 정보를 같이 넣음 -> 블록의 크기는 8의 배수이므로 맨 아래 3비트는 원래 0 -> 맨 마지막 비트에 할당 여부를 저장 
#define PACK(size, alloc) ((size) | (alloc))

#define GET(p) (*(unsigned int *)(p)) // p가 가리키는 곳의 값 꺼내옴 
#define PUT(p, val) (*(unsigned int *)(p) = (val)) // P가 가리키는 곳에 VAL 값 저장 

#define GET_SIZE(p) (GET(p) & ~0x7) // 헤더, 풋터 안에 들어있는 값에서 크기만 뽑아옴
#define GET_ALLOC(p) (GET(p) & 0x1) // 헤더, 풋터 안에 들어있는 값에서 할당 비트만 꺼내는 것 

// bp는 payload 시작주소 가리킴 
#define HDRP(bp) ((char *)(bp) - WSIZE) // bp가 주어졌을 때 그 블록의 헤더 주소를 구하는 것 
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE) // bp가 주어졌을 때 그 블록의 풋터 주소를 구하는 것 

#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE)))// bp가 주어졌을 때 다음 블록의 bp를 구하는 것 
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))// bp가 주어졌을 때 이전 블록의 bp를 구하는 것 

#define MAX(x, y) ((x) > (y) ? (x) : (y))

// 힙 시작 가리키는 포인터 
static char *heap_listp;
static char *last_listp;
/* 
 * mm_init - initialize the malloc package.
 */
// 힙 초기화 함수 
int mm_init(void)
{
    if ((heap_listp = mem_sbrk(4 * WSIZE)) == (void *)-1) // 힙에서 처음 16 바이트 확보 
      return -1; 
    // 확보한 16 바이트 안에 값을 써 넣음

    PUT(heap_listp, 0); // 힙의 맨 첫 칸에 0 저장 (padding)
    PUT(heap_listp + WSIZE, PACK(DSIZE, 1)); // 두 번째 칸에 PACK(8, 1) = 9 저장 (prologue header)
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1)); // 세 번쨰 칸에 PACK(8, 1) = 9 저장 (prologue footer)
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1)); // 네 번째 칸에 PACK(0, 1) = 1 저장 (epilogue header)
    heap_listp += (2 * WSIZE); // 포인터를 앞으로 8 바이트 옮김 
    last_listp = heap_listp;

    // 프롤로그와 에필로그는 힙의 시작과 끝에 있는 가짜 할당 블록 -> coalesce 할 때 경계 처리를 편하게 하려고 
    if (extend_heap(CHUNKSIZE / WSIZE) == NULL) // 위에서는 힙의 뼈대만 만들었고 이제 실제로 사용할 수 있는 큰 free block 하나를 추가로 만들고자 함 
      return -1; // 힙 늘리는 것이 실패하면 -1 반환 
    return 0;
}

static void *extend_heap(size_t words)
{
    char *bp; // 새로 늘어난 free block의 payload 시작 주소 
    size_t size; // size는 실제로 늘릴 바이트 수 

    /* 정렬을 유지하기 위해 짝수 개 워드로 맞춤 */
    size = (words % 2) ? (words + 1) * WSIZE : words * WSIZE;

    if ((long)(bp = mem_sbrk(size)) == -1) // 힙을 size 만큼 늘려 달라고 요청 -> 성공하면 bp는 새로 늘어난 영역의 시작 주소를 받음 
        return NULL; // 실패하면 NULL 반환환

    /* 새 free block의 header / footer 설정 -> 새로 확보한 영역을 free block 하나로 설정하는 부분  */
    PUT(HDRP(bp), PACK(size, 0)); // 헤더에 size, alloc = 0
    PUT(FTRP(bp), PACK(size, 0)); // 풋터에 size, alloc = 0

    /* 새 epilogue header 다시 설정 */
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));

    /* 이전 블록이 free였다면 합치기, allocated 면 자기 자신 반환  */
    return coalesce(bp);
}

/*  
 * mm_malloc - Allocate a block by incrementing the brk pointer.
 *     Always allocate a block whose size is a multiple of the alignment.
 */
void *mm_malloc(size_t size)
{
    // int newsize = ALIGN(size + SIZE_T_SIZE); // 요청할 크기 size 에다가 앞에 저장할 크기칸 SIZE_T_SIZE 를 더하고 전체를 8의 배수로 맞춤 
    // void *p = mem_sbrk(newsize); // 힙 늘림 
    // if (p == (void *)-1) // 힙 늘리는 것이 실패하면 NULL 반환 
	// return NULL;
    // else { // 힙 늘리는 것이 성공하면 
    //     *(size_t *)p = size; // 맨 앞에 저장할 크기 정보 칸에 요청할 크기 size 저장 
    //     return (void *)((char *)p + SIZE_T_SIZE); // 맨 앞에 저장할 크기 정보 칸 다음부터 실제 할당된 메모리 반환 
    // } // 앞의 크기 저장칸은 숨기고 그 뒤 payload 반환하는 것 

    size_t asize;      // 실제 할당할 블록 크기 
    size_t extendsize; // 힙을 얼마나 늘릴지 
    char *bp;

    /* 사용자가 0바이트 요청하면 그냥 NULL 반환 */
    if (size == 0)
        return NULL;

    /* 블록 크기를 오버헤드와 정렬 요구사항을 포함하도록 조정 */
    if (size <= DSIZE) // 블록 크기가 8 바이트 이하면 16 바이트로 조정
        asize = 2 * DSIZE; // 헤더 4 바이트 + 풋터 4 바이트 + 최소 payload 공간 고려하면 최소 16 바이트 필요 
    else
        asize = DSIZE * ((size + DSIZE + (DSIZE - 1)) / DSIZE); // (x + (n - 1)) / n 가 x를 n으로 나눌 때 올림하는 공식 

    // free 리스트를 돌면서 asize 이상인 블록을 찾음 -> 찾으면 bp에 블록 주소 저장
    if ((bp = find_fit(asize)) != NULL) {
        place(bp, asize); // 해당 주소에 블록 할당
        return bp; // 해당 주소 반환
    }

    // 맞는 free block을 못 찾으면 힙 늘림 
    extendsize = MAX(asize, CHUNKSIZE); // 힙을 늘릴 때 얼마나 늘릴지 정하는 것 -> 요청 크기가 크면 그만큼, 아니면 기본 단위  CHUNKSIZE 만큼 늘림 
    if ((bp = extend_heap(extendsize / WSIZE)) == NULL) // 힙을 실제로 늘림 -> 성공하면 새 free block의 bp 를 받음 
        return NULL;

    // 새로 늘린 free block 안에 블록 배치하고 그 주소 반환 
    place(bp, asize);
    return bp;
}

static void *find_fit(size_t asize)
{
    // first fit 
    char *bp;

    // // 에필로그 헤더 size = 0이므로 에필로그 만나면 종료 
    // for (bp = heap_listp; GET_SIZE(HDRP(bp)) > 0; bp = NEXT_BLKP(bp)) {
    //     if (!(GET_ALLOC(HDRP(bp))) && (asize <= GET_SIZE(HDRP(bp)))) {
    //         return bp;
    //     }
    // }
    // return NULL;

    // next fit

    /* last_listp가 NULL이면 시작점은 heap_listp */
    if (last_listp == NULL)
        last_listp = heap_listp;

    /* 1차 탐색: last_listp부터 힙 끝(에필로그 전)까지 */
    for (bp = last_listp; GET_SIZE(HDRP(bp)) > 0; bp = NEXT_BLKP(bp)) {
        if (!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            last_listp = bp;   // 찾은 위치 기억
            return bp;
        }
    }

    /* 2차 탐색: 힙 처음부터 last_listp 직전까지 */
    for (bp = heap_listp; bp < last_listp; bp = NEXT_BLKP(bp)) {
        if (!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            last_listp = bp;   // 찾은 위치 기억
            return bp;
        }
    }

    return NULL;
}

static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    char *original_bp = bp;

    if ((csize - asize) >= (2 * DSIZE)) {
        PUT(HDRP(original_bp), PACK(asize, 1));
        PUT(FTRP(original_bp), PACK(asize, 1));

        char *next_bp = NEXT_BLKP(original_bp);
        PUT(HDRP(next_bp), PACK(csize - asize, 0));
        PUT(FTRP(next_bp), PACK(csize - asize, 0));

        last_listp = next_bp;   // 남은 free block부터 다음 탐색 시작
    }
    else {
        PUT(HDRP(original_bp), PACK(csize, 1));
        PUT(FTRP(original_bp), PACK(csize, 1));

        last_listp = NEXT_BLKP(original_bp);  // 다음 블록부터 시작
    }
}



/*
 * mm_free - Freeing a block does nothing.
 */
void mm_free(void *ptr)
{
    size_t size = GET_SIZE(HDRP(ptr)); // header 위치로 이동해서 header안에서 size 꺼냄 

    // header와 footer를 free 상태로 만드는 것  
    PUT(HDRP(ptr), PACK(size, 0)); // 헤더에 size, alloc = 0
    PUT(FTRP(ptr), PACK(size, 0)); // 풋터에 size, alloc = 0
    coalesce(ptr); // 앞 뒤 블록과 합치기 
}


static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp))); // 앞 블록 상태 -> prev는 footer로 확인
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp))); // 뒤 블록 상태 -> next는 header로 확인
    size_t size = GET_SIZE(HDRP(bp)); // 현재 블록 크기 

    /* Case 1: 둘 다 allocated */
    if (prev_alloc && next_alloc) {
        return bp; // 둘 다 allocated 면 자기 자신 반환 
    }

    /* Case 2: next만 free */
    else if (prev_alloc && !next_alloc) {
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
    }

    /* Case 3: prev만 free */
    else if (!prev_alloc && next_alloc) {
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }

    /* Case 4: 둘 다 free */
    else {
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(FTRP(NEXT_BLKP(bp)));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
    }

    last_listp = bp;
    return bp;
}

/*
 * mm_realloc - Implemented simply in terms of mm_malloc and mm_free
 */
void *mm_realloc(void *ptr, size_t size)
{
    // 예외 처리 제일 먼저하기
    if (ptr == NULL)
        return mm_malloc(size);

    if (size == 0) {
        mm_free(ptr);
        return NULL;
    }

    size_t oldsize = GET_SIZE(HDRP(ptr));     // 예전 블록 전체 크기
    size_t copySize = oldsize - DSIZE;        // 예전 payload 크기 


    // size는 사용자가 원하는 payload 크기 (전체 블록 X) -> 전체 블록 크기인 asize 구해줌
    size_t asize;
    if (size <= DSIZE) // 블록 크기가 8 바이트 이하면 16 바이트로 조정
        asize = 2 * DSIZE; // 헤더 4 바이트 + 풋터 4 바이트 + 최소 payload 공간 고려하면 최소 16 바이트 필요 
    else
        asize = DSIZE * ((size + DSIZE + (DSIZE - 1)) / DSIZE); // (x + (n - 1)) / n 가 x를 n으로 나눌 때 올림하는 공식 


    // 1) 이미 현재 블록 충분히 크면 ptr 반환 
    // 더 작게 만드는 realloc이면 필요한 경우 split만 하고 그대로 반환 

    if (GET_SIZE(HDRP(ptr)) >= asize) { 
        return ptr;
    }

    

    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(ptr)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(ptr)));
    size_t prevsize = GET_SIZE(HDRP(PREV_BLKP(ptr)));
    size_t nextsize = GET_SIZE(HDRP(NEXT_BLKP(ptr)));

    /* 2) 뒤 블록만 free */
    if (!next_alloc && oldsize + nextsize >= asize) {
        size_t total = oldsize + nextsize;
        size_t remain = total - asize;

        if (remain >= 2 * DSIZE) {
            PUT(HDRP(ptr), PACK(asize, 1));
            PUT(FTRP(ptr), PACK(asize, 1));

            void *nbp = NEXT_BLKP(ptr);
            PUT(HDRP(nbp), PACK(remain, 0));
            PUT(FTRP(nbp), PACK(remain, 0));
            last_listp = nbp;
        } else {
            PUT(HDRP(ptr), PACK(total, 1));
            PUT(FTRP(ptr), PACK(total, 1));
            last_listp = ptr;
        }
        return ptr;
    }

    /* 3) 앞 블록만 free */
    if (!prev_alloc && oldsize + prevsize >= asize) {
        void *newptr = PREV_BLKP(ptr);
        size_t total = oldsize + prevsize;
        size_t remain = total - asize;

        /* 먼저 데이터 이동 */
        memmove(newptr, ptr, copySize);

        if (remain >= 2 * DSIZE) {
            PUT(HDRP(newptr), PACK(asize, 1));
            PUT(FTRP(newptr), PACK(asize, 1));

            void *nbp = NEXT_BLKP(newptr);
            PUT(HDRP(nbp), PACK(remain, 0));
            PUT(FTRP(nbp), PACK(remain, 0));
            last_listp = nbp;
        } else {
            PUT(HDRP(newptr), PACK(total, 1));
            PUT(FTRP(newptr), PACK(total, 1));
            last_listp = newptr;
        }
        return newptr;
    }

    /* 4) 앞뒤 둘 다 free */
    if (!prev_alloc && !next_alloc && oldsize + prevsize + nextsize >= asize) {
        void *newptr = PREV_BLKP(ptr);
        size_t total = oldsize + prevsize + nextsize;
        size_t remain = total - asize;

        memmove(newptr, ptr, copySize);

        if (remain >= 2 * DSIZE) {
            PUT(HDRP(newptr), PACK(asize, 1));
            PUT(FTRP(newptr), PACK(asize, 1));

            void *nbp = NEXT_BLKP(newptr);
            PUT(HDRP(nbp), PACK(remain, 0));
            PUT(FTRP(nbp), PACK(remain, 0));
            last_listp = nbp;
        } else {
            PUT(HDRP(newptr), PACK(total, 1));
            PUT(FTRP(newptr), PACK(total, 1));
            last_listp = newptr;
        }
        return newptr;
    }

    
    void *newptr = mm_malloc(size); // 새 블록을 새로 받음 
    if (newptr == NULL)
      return NULL;
    
    memcpy(newptr, ptr, copySize); // 옛 데이터 일부를 새 블록으로 memcpy 
    mm_free(ptr); // 옛 블록 해제 
    
    return newptr; // 새 블록 반환 
}
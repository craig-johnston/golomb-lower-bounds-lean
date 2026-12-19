import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24509 : Forces 14 118 11 [1,6,0,4,0,9,0,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step24510 : Forces 14 118 11 [1,6,10,4,0,9,0,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b6d529282641cc3c62902946),(666,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148)] ?_
  decide +kernel

theorem step24511 : Forces 14 118 11 [1,6,0,4,10,9,0,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db6cb4a0a92730839441c834518828c2),(334,p 0x6db6cb4a0a92730839439c834518828c2),(333,p 0x6db64a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step45392 : Forces 14 118 12 [1,6,0,4,0,9,10,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45393 : Forces 14 118 12 [1,6,11,4,0,9,10,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step45394 : Forces 14 118 12 [1,6,0,4,11,9,10,8,0,0,0,2,3] [] Required := by
  refine priced 10002 [(526,p 0xdb6d96940a49c4a4c34518828c2),(176,p 0xdb6d94940949c4a4c2c518828c2),(351,p 0x6db54a4a04a4e24418820c2),(175,p 0x6d75494a04a4e24418820c2),(176,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step45395 : Forces 14 118 12 [1,6,0,4,0,9,10,8,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45396 : Forces 14 118 12 [1,6,0,4,0,9,10,8,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step83896 : Forces 14 118 13 [1,6,0,4,0,9,10,8,0,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step83897 : Forces 14 118 13 [1,6,12,4,0,9,10,8,0,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83898 : Forces 14 118 13 [1,6,0,4,12,9,10,8,0,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159920 : Forces 14 118 15 [1,6,0,4,0,9,10,8,12,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159921 : Forces 14 118 15 [1,6,14,4,0,9,10,8,12,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step159922 : Forces 14 118 15 [1,6,0,4,14,9,10,8,12,0,11,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step159923 : Forces 14 118 15 [1,6,0,4,0,9,10,8,12,14,11,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step131371 : Forces 14 118 14 [1,6,0,4,0,9,10,8,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step159920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159921⟩, True.intro⟩, step159922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83899 : Forces 14 118 13 [1,6,0,4,0,9,10,8,12,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131371
  decide +kernel

theorem step83900 : Forces 14 118 13 [1,6,0,4,0,9,10,8,0,12,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step45397 : Forces 14 118 12 [1,6,0,4,0,9,10,8,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step83896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83897⟩, True.intro⟩, step83898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83899⟩, step83900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24512 : Forces 14 118 11 [1,6,0,4,0,9,10,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45393⟩, True.intro⟩, step45394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45395⟩, step45396⟩, step45397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45398 : Forces 14 118 12 [1,6,0,4,0,9,0,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45399 : Forces 14 118 12 [1,6,11,4,0,9,0,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step45400 : Forces 14 118 12 [1,6,0,4,11,9,0,8,10,0,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step83901 : Forces 14 118 13 [1,6,0,4,0,9,11,8,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83902 : Forces 14 118 13 [1,6,12,4,0,9,11,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step83903 : Forces 14 118 13 [1,6,0,4,12,9,11,8,10,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48b520528e34618828c2),(1,p 0x1b6cd52452902c518828c2)] ?_
  decide +kernel

theorem step83904 : Forces 14 118 13 [1,6,0,4,0,9,11,8,10,12,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad2356822414834618830c2),(555,p 0x1b356a1a314824418820c2)] ?_
  decide +kernel

theorem step131372 : Forces 14 118 14 [1,6,0,4,0,9,11,8,10,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131373 : Forces 14 118 14 [1,6,13,4,0,9,11,8,10,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131374 : Forces 14 118 14 [1,6,0,4,13,9,11,8,10,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131375 : Forces 14 118 14 [1,6,0,4,0,9,11,8,10,13,12,2,3] [] Required := by
  refine priced 10001 [(556,p 0x22394834518828c2),(555,p 0x1e31482c518820c2)] ?_
  decide +kernel

theorem step83905 : Forces 14 118 13 [1,6,0,4,0,9,11,8,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step131372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131373⟩, True.intro⟩, step131374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45401 : Forces 14 118 12 [1,6,0,4,0,9,11,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step83901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83902⟩, True.intro⟩, step83903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83904⟩, step83905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45402 : Forces 14 118 12 [1,6,0,4,0,9,0,8,10,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step83906 : Forces 14 118 13 [1,6,0,4,0,9,0,8,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83907 : Forces 14 118 13 [1,6,12,4,0,9,0,8,10,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83908 : Forces 14 118 13 [1,6,0,4,12,9,0,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159924 : Forces 14 118 15 [1,6,0,4,0,9,12,8,10,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159925 : Forces 14 118 15 [1,6,14,4,0,9,12,8,10,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step159926 : Forces 14 118 15 [1,6,0,4,14,9,12,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step159927 : Forces 14 118 15 [1,6,0,4,0,9,12,8,10,14,11,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step131376 : Forces 14 118 14 [1,6,0,4,0,9,12,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step159924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159925⟩, True.intro⟩, step159926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83909 : Forces 14 118 13 [1,6,0,4,0,9,12,8,10,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131376
  decide +kernel

theorem step83910 : Forces 14 118 13 [1,6,0,4,0,9,0,8,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45403 : Forces 14 118 12 [1,6,0,4,0,9,0,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step83906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83907⟩, True.intro⟩, step83908⟩, True.intro⟩, step83909⟩, True.intro⟩, True.intro⟩, step83910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24513 : Forces 14 118 11 [1,6,0,4,0,9,0,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45399⟩, True.intro⟩, step45400⟩, True.intro⟩, step45401⟩, True.intro⟩, True.intro⟩, step45402⟩, step45403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24514 : Forces 14 118 11 [1,6,0,4,0,9,0,8,0,10,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step45404 : Forces 14 118 12 [1,6,0,4,0,9,0,8,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step45405 : Forces 14 118 12 [1,6,11,4,0,9,0,8,0,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45406 : Forces 14 118 12 [1,6,0,4,11,9,0,8,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step131377 : Forces 14 118 14 [1,6,0,4,0,9,11,8,0,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step131378 : Forces 14 118 14 [1,6,13,4,0,9,11,8,0,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step131379 : Forces 14 118 14 [1,6,0,4,13,9,11,8,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step159928 : Forces 14 118 15 [1,6,0,4,0,9,11,8,13,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159929 : Forces 14 118 15 [1,6,14,4,0,9,11,8,13,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step180483 : Forces 14 118 17 [1,6,0,4,14,9,11,8,13,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180484 : Forces 14 118 17 [1,6,16,4,14,9,11,8,13,0,10,2,3] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step180485 : Forces 14 118 17 [1,6,0,4,14,9,11,8,13,16,10,2,3] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step173373 : Forces 14 118 16 [1,6,0,4,14,9,11,8,13,0,10,2,3] [] Required := by
  refine splitGap ?_ step180483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159930 : Forces 14 118 15 [1,6,0,4,14,9,11,8,13,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173373
  decide +kernel

theorem step159931 : Forces 14 118 15 [1,6,0,4,0,9,11,8,13,14,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step131380 : Forces 14 118 14 [1,6,0,4,0,9,11,8,13,0,10,2,3] [] Required := by
  refine splitGap ?_ step159928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159929⟩, True.intro⟩, step159930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131381 : Forces 14 118 14 [1,6,0,4,0,9,11,8,0,13,10,2,3] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step83911 : Forces 14 118 13 [1,6,0,4,0,9,11,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step131377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131378⟩, True.intro⟩, step131379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131380⟩, step131381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45407 : Forces 14 118 12 [1,6,0,4,0,9,11,8,0,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83911
  decide +kernel

theorem step131382 : Forces 14 118 14 [1,6,0,4,0,9,0,8,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131383 : Forces 14 118 14 [1,6,13,4,0,9,0,8,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step159932 : Forces 14 118 15 [1,6,0,4,13,9,0,8,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159933 : Forces 14 118 15 [1,6,14,4,13,9,0,8,11,0,10,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step159934 : Forces 14 118 15 [1,6,0,4,13,9,14,8,11,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step159935 : Forces 14 118 15 [1,6,0,4,13,9,0,8,11,14,10,2,3] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step131384 : Forces 14 118 14 [1,6,0,4,13,9,0,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step159932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159934⟩, True.intro⟩, True.intro⟩, step159935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159936 : Forces 14 118 15 [1,6,0,4,0,9,13,8,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159937 : Forces 14 118 15 [1,6,14,4,0,9,13,8,11,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step180486 : Forces 14 118 17 [1,6,0,4,14,9,13,8,11,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180487 : Forces 14 118 17 [1,6,16,4,14,9,13,8,11,0,10,2,3] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step180488 : Forces 14 118 17 [1,6,0,4,14,9,13,8,11,16,10,2,3] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step173374 : Forces 14 118 16 [1,6,0,4,14,9,13,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step180486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159938 : Forces 14 118 15 [1,6,0,4,14,9,13,8,11,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173374
  decide +kernel

theorem step159939 : Forces 14 118 15 [1,6,0,4,0,9,13,8,11,14,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131385 : Forces 14 118 14 [1,6,0,4,0,9,13,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step159936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159937⟩, True.intro⟩, step159938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131386 : Forces 14 118 14 [1,6,0,4,0,9,0,8,11,13,10,2,3] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step83912 : Forces 14 118 13 [1,6,0,4,0,9,0,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step131382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131383⟩, True.intro⟩, step131384⟩, True.intro⟩, step131385⟩, True.intro⟩, True.intro⟩, step131386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45408 : Forces 14 118 12 [1,6,0,4,0,9,0,8,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83912
  decide +kernel

theorem step45409 : Forces 14 118 12 [1,6,0,4,0,9,0,8,0,11,10,2,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step24515 : Forces 14 118 11 [1,6,0,4,0,9,0,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45405⟩, True.intro⟩, step45406⟩, True.intro⟩, step45407⟩, True.intro⟩, step45408⟩, step45409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13082 : Forces 14 118 10 [1,6,0,4,0,9,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24510⟩, True.intro⟩, step24511⟩, True.intro⟩, step24512⟩, True.intro⟩, step24513⟩, step24514⟩, step24515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24516 : Forces 14 118 11 [1,6,0,4,0,0,9,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step24517 : Forces 14 118 11 [1,6,10,4,0,0,9,8,0,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step24518 : Forces 14 118 11 [1,6,0,4,10,0,9,8,0,0,0,2,3] [] Required := by
  refine priced 9998 [(368,p 0x6db6cb4a0524e4c8314418834518828c2),(367,p 0x6db6ca4a0524e4c8314398834518828c2),(294,p 0x6db5ca4a04a4e44731439882c518828c2),(221,p 0x1b5494a4318c),(294,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step45410 : Forces 14 118 12 [1,6,0,4,0,10,9,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45411 : Forces 14 118 12 [1,6,11,4,0,10,9,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step45412 : Forces 14 118 12 [1,6,0,4,11,10,9,8,0,0,0,2,3] [] Required := by
  refine priced 10002 [(526,p 0xdb6d96940a49c4a4c34518828c2),(176,p 0xdb6d94940949c4a4c2c518828c2),(351,p 0x6db54a4a04a4e24418820c2),(175,p 0x6d75494a04a4e24418820c2),(176,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step45413 : Forces 14 118 12 [1,6,0,4,0,10,9,8,11,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45414 : Forces 14 118 12 [1,6,0,4,0,10,9,8,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step83913 : Forces 14 118 13 [1,6,0,4,0,10,9,8,0,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step83914 : Forces 14 118 13 [1,6,12,4,0,10,9,8,0,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83915 : Forces 14 118 13 [1,6,0,4,12,10,9,8,0,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159940 : Forces 14 118 15 [1,6,0,4,0,10,9,8,12,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159941 : Forces 14 118 15 [1,6,14,4,0,10,9,8,12,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step173375 : Forces 14 118 16 [1,6,0,4,14,10,9,8,12,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173376 : Forces 14 118 16 [1,6,15,4,14,10,9,8,12,0,11,2,3] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step173377 : Forces 14 118 16 [1,6,0,4,14,10,9,8,12,15,11,2,3] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step159942 : Forces 14 118 15 [1,6,0,4,14,10,9,8,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step173375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159943 : Forces 14 118 15 [1,6,0,4,0,10,9,8,12,14,11,2,3] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step131387 : Forces 14 118 14 [1,6,0,4,0,10,9,8,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step159940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159941⟩, True.intro⟩, step159942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83916 : Forces 14 118 13 [1,6,0,4,0,10,9,8,12,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131387
  decide +kernel

theorem step83917 : Forces 14 118 13 [1,6,0,4,0,10,9,8,0,12,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step45415 : Forces 14 118 12 [1,6,0,4,0,10,9,8,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step83913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83914⟩, True.intro⟩, step83915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83916⟩, step83917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24519 : Forces 14 118 11 [1,6,0,4,0,10,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45411⟩, True.intro⟩, step45412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45413⟩, step45414⟩, step45415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45416 : Forces 14 118 12 [1,6,0,4,0,0,9,8,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45417 : Forces 14 118 12 [1,6,11,4,0,0,9,8,10,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step83918 : Forces 14 118 13 [1,6,0,4,11,0,9,8,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step83919 : Forces 14 118 13 [1,6,12,4,11,0,9,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step83920 : Forces 14 118 13 [1,6,0,4,11,12,9,8,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step83921 : Forces 14 118 13 [1,6,0,4,11,0,9,8,10,12,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab50d5a45ad04c831441882c518828c2),(208,p 0x6cd5a85ad244831439882c518828c2),(104,p 0x6cd5a85ad244831439882c518820c2),(209,p 0x6cd5a85ad244731431882c518820c2)] ?_
  decide +kernel

theorem step83922 : Forces 14 118 13 [1,6,0,4,11,0,9,8,10,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45418 : Forces 14 118 12 [1,6,0,4,11,0,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step83918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83919⟩, True.intro⟩, True.intro⟩, step83920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83921⟩, step83922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83923 : Forces 14 118 13 [1,6,0,4,0,11,9,8,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83924 : Forces 14 118 13 [1,6,12,4,0,11,9,8,10,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step83925 : Forces 14 118 13 [1,6,0,4,12,11,9,8,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step131388 : Forces 14 118 14 [1,6,0,4,0,11,9,8,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step131389 : Forces 14 118 14 [1,6,13,4,0,11,9,8,10,12,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step131390 : Forces 14 118 14 [1,6,0,4,13,11,9,8,10,12,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step131391 : Forces 14 118 14 [1,6,0,4,0,11,9,8,10,12,13,2,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step83926 : Forces 14 118 13 [1,6,0,4,0,11,9,8,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step131388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131389⟩, True.intro⟩, step131390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83927 : Forces 14 118 13 [1,6,0,4,0,11,9,8,10,0,12,2,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45419 : Forces 14 118 12 [1,6,0,4,0,11,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step83923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83924⟩, True.intro⟩, step83925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83926⟩, step83927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45420 : Forces 14 118 12 [1,6,0,4,0,0,9,8,10,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step83928 : Forces 14 118 13 [1,6,0,4,0,0,9,8,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step83929 : Forces 14 118 13 [1,6,12,4,0,0,9,8,10,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83930 : Forces 14 118 13 [1,6,0,4,12,0,9,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159944 : Forces 14 118 15 [1,6,0,4,0,12,9,8,10,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159945 : Forces 14 118 15 [1,6,14,4,0,12,9,8,10,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step159946 : Forces 14 118 15 [1,6,0,4,14,12,9,8,10,0,11,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step159947 : Forces 14 118 15 [1,6,0,4,0,12,9,8,10,14,11,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131392 : Forces 14 118 14 [1,6,0,4,0,12,9,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step159944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159945⟩, True.intro⟩, step159946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83931 : Forces 14 118 13 [1,6,0,4,0,12,9,8,10,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131392
  decide +kernel

theorem step83932 : Forces 14 118 13 [1,6,0,4,0,0,9,8,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step45421 : Forces 14 118 12 [1,6,0,4,0,0,9,8,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step83928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83929⟩, True.intro⟩, step83930⟩, step83931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24520 : Forces 14 118 11 [1,6,0,4,0,0,9,8,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45417⟩, True.intro⟩, step45418⟩, step45419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45420⟩, step45421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24521 : Forces 14 118 11 [1,6,0,4,0,0,9,8,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step45422 : Forces 14 118 12 [1,6,0,4,0,0,9,8,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step45423 : Forces 14 118 12 [1,6,11,4,0,0,9,8,0,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45424 : Forces 14 118 12 [1,6,0,4,11,0,9,8,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step131393 : Forces 14 118 14 [1,6,0,4,0,11,9,8,0,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step131394 : Forces 14 118 14 [1,6,13,4,0,11,9,8,0,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step131395 : Forces 14 118 14 [1,6,0,4,13,11,9,8,0,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step159948 : Forces 14 118 15 [1,6,0,4,0,11,9,8,13,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159949 : Forces 14 118 15 [1,6,14,4,0,11,9,8,13,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step180489 : Forces 14 118 17 [1,6,0,4,14,11,9,8,13,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180490 : Forces 14 118 17 [1,6,16,4,14,11,9,8,13,0,10,2,3] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step180491 : Forces 14 118 17 [1,6,0,4,14,11,9,8,13,16,10,2,3] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step173378 : Forces 14 118 16 [1,6,0,4,14,11,9,8,13,0,10,2,3] [] Required := by
  refine splitGap ?_ step180489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159950 : Forces 14 118 15 [1,6,0,4,14,11,9,8,13,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173378
  decide +kernel

theorem step159951 : Forces 14 118 15 [1,6,0,4,0,11,9,8,13,14,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step131396 : Forces 14 118 14 [1,6,0,4,0,11,9,8,13,0,10,2,3] [] Required := by
  refine splitGap ?_ step159948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159949⟩, True.intro⟩, step159950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131397 : Forces 14 118 14 [1,6,0,4,0,11,9,8,0,13,10,2,3] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step83933 : Forces 14 118 13 [1,6,0,4,0,11,9,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step131393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131394⟩, True.intro⟩, step131395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131396⟩, step131397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45425 : Forces 14 118 12 [1,6,0,4,0,11,9,8,0,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83933
  decide +kernel

theorem step131398 : Forces 14 118 14 [1,6,0,4,0,0,9,8,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step131399 : Forces 14 118 14 [1,6,13,4,0,0,9,8,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step131400 : Forces 14 118 14 [1,6,0,4,13,0,9,8,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step159952 : Forces 14 118 15 [1,6,0,4,0,13,9,8,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159953 : Forces 14 118 15 [1,6,14,4,0,13,9,8,11,0,10,2,3] [] Required := by
  refine priced 5 [(1,p 0x354a1a2948),(1,p 0xa528314a)] ?_
  decide +kernel

theorem step180492 : Forces 14 118 17 [1,6,0,4,14,13,9,8,11,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180493 : Forces 14 118 17 [1,6,16,4,14,13,9,8,11,0,10,2,3] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step180494 : Forces 14 118 17 [1,6,0,4,14,13,9,8,11,16,10,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173379 : Forces 14 118 16 [1,6,0,4,14,13,9,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step180492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159954 : Forces 14 118 15 [1,6,0,4,14,13,9,8,11,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173379
  decide +kernel

theorem step159955 : Forces 14 118 15 [1,6,0,4,0,13,9,8,11,14,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131401 : Forces 14 118 14 [1,6,0,4,0,13,9,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step159952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159953⟩, True.intro⟩, step159954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131402 : Forces 14 118 14 [1,6,0,4,0,0,9,8,11,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step83934 : Forces 14 118 13 [1,6,0,4,0,0,9,8,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step131398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131399⟩, True.intro⟩, step131400⟩, step131401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45426 : Forces 14 118 12 [1,6,0,4,0,0,9,8,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83934
  decide +kernel

theorem step45427 : Forces 14 118 12 [1,6,0,4,0,0,9,8,0,11,10,2,3] [] Required := by
  refine priced 9998 [(769,p 0xd94940949c89e39482c418820c2),(769,p 0xa94940949c89e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step24522 : Forces 14 118 11 [1,6,0,4,0,0,9,8,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45423⟩, True.intro⟩, step45424⟩, step45425⟩, True.intro⟩, True.intro⟩, step45426⟩, step45427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13083 : Forces 14 118 10 [1,6,0,4,0,0,9,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24517⟩, True.intro⟩, step24518⟩, step24519⟩, True.intro⟩, True.intro⟩, step24520⟩, step24521⟩, step24522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24523 : Forces 14 118 11 [1,6,0,4,0,0,0,8,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24524 : Forces 14 118 11 [1,6,10,4,0,0,0,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step24525 : Forces 14 118 11 [1,6,0,4,10,0,0,8,9,0,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x6db35491aa4154c9314418834618830c2),(363,p 0x6db354916a4154c8314418834518828c2),(182,p 0x6db354916a4154c8314398834518828c2),(182,p 0x6db2d4914a41344731439882c518828c2),(364,p 0x36529444631820c6)] ?_
  decide +kernel

theorem step45428 : Forces 14 118 12 [1,6,0,4,0,10,0,8,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45429 : Forces 14 118 12 [1,6,11,4,0,10,0,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step45430 : Forces 14 118 12 [1,6,0,4,11,10,0,8,9,0,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step83935 : Forces 14 118 13 [1,6,0,4,0,10,11,8,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83936 : Forces 14 118 13 [1,6,12,4,0,10,11,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step83937 : Forces 14 118 13 [1,6,0,4,12,10,11,8,9,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48b520528e34618828c2),(1,p 0x1b6cd52452902c518828c2)] ?_
  decide +kernel

theorem step83938 : Forces 14 118 13 [1,6,0,4,0,10,11,8,9,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step83939 : Forces 14 118 13 [1,6,0,4,0,10,11,8,9,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45431 : Forces 14 118 12 [1,6,0,4,0,10,11,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step83935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83936⟩, True.intro⟩, step83937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83938⟩, step83939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45432 : Forces 14 118 12 [1,6,0,4,0,10,0,8,9,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step83940 : Forces 14 118 13 [1,6,0,4,0,10,0,8,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83941 : Forces 14 118 13 [1,6,12,4,0,10,0,8,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83942 : Forces 14 118 13 [1,6,0,4,12,10,0,8,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159956 : Forces 14 118 15 [1,6,0,4,0,10,12,8,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159957 : Forces 14 118 15 [1,6,14,4,0,10,12,8,9,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step173380 : Forces 14 118 16 [1,6,0,4,14,10,12,8,9,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173381 : Forces 14 118 16 [1,6,15,4,14,10,12,8,9,0,11,2,3] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step173382 : Forces 14 118 16 [1,6,0,4,14,10,12,8,9,15,11,2,3] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step159958 : Forces 14 118 15 [1,6,0,4,14,10,12,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step173380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159959 : Forces 14 118 15 [1,6,0,4,0,10,12,8,9,14,11,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step131403 : Forces 14 118 14 [1,6,0,4,0,10,12,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step159956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159957⟩, True.intro⟩, step159958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83943 : Forces 14 118 13 [1,6,0,4,0,10,12,8,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131403
  decide +kernel

theorem step83944 : Forces 14 118 13 [1,6,0,4,0,10,0,8,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45433 : Forces 14 118 12 [1,6,0,4,0,10,0,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step83940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83941⟩, True.intro⟩, step83942⟩, True.intro⟩, step83943⟩, True.intro⟩, True.intro⟩, step83944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24526 : Forces 14 118 11 [1,6,0,4,0,10,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45429⟩, True.intro⟩, step45430⟩, True.intro⟩, step45431⟩, True.intro⟩, True.intro⟩, step45432⟩, step45433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45434 : Forces 14 118 12 [1,6,0,4,0,0,10,8,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45435 : Forces 14 118 12 [1,6,11,4,0,0,10,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step83945 : Forces 14 118 13 [1,6,0,4,11,0,10,8,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step83946 : Forces 14 118 13 [1,6,12,4,11,0,10,8,9,0,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step83947 : Forces 14 118 13 [1,6,0,4,11,12,10,8,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step83948 : Forces 14 118 13 [1,6,0,4,11,0,10,8,9,12,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab50d5a45ad04c831441882c518828c2),(208,p 0x6cd5a85ad244831439882c518828c2),(104,p 0x6cd5a85ad244831439882c518820c2),(209,p 0x6cd5a85ad244731431882c518820c2)] ?_
  decide +kernel

theorem step83949 : Forces 14 118 13 [1,6,0,4,11,0,10,8,9,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45436 : Forces 14 118 12 [1,6,0,4,11,0,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step83945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83946⟩, True.intro⟩, True.intro⟩, step83947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83948⟩, step83949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83950 : Forces 14 118 13 [1,6,0,4,0,11,10,8,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83951 : Forces 14 118 13 [1,6,12,4,0,11,10,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step83952 : Forces 14 118 13 [1,6,0,4,12,11,10,8,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step83953 : Forces 14 118 13 [1,6,0,4,0,11,10,8,9,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step83954 : Forces 14 118 13 [1,6,0,4,0,11,10,8,9,0,12,2,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step45437 : Forces 14 118 12 [1,6,0,4,0,11,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step83950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83951⟩, True.intro⟩, step83952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83953⟩, step83954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45438 : Forces 14 118 12 [1,6,0,4,0,0,10,8,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step83955 : Forces 14 118 13 [1,6,0,4,0,0,10,8,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step83956 : Forces 14 118 13 [1,6,12,4,0,0,10,8,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83957 : Forces 14 118 13 [1,6,0,4,12,0,10,8,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159960 : Forces 14 118 15 [1,6,0,4,0,12,10,8,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159961 : Forces 14 118 15 [1,6,14,4,0,12,10,8,9,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step159962 : Forces 14 118 15 [1,6,0,4,14,12,10,8,9,0,11,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step159963 : Forces 14 118 15 [1,6,0,4,0,12,10,8,9,14,11,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step131404 : Forces 14 118 14 [1,6,0,4,0,12,10,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step159960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159961⟩, True.intro⟩, step159962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83958 : Forces 14 118 13 [1,6,0,4,0,12,10,8,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131404
  decide +kernel

theorem step83959 : Forces 14 118 13 [1,6,0,4,0,0,10,8,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step45439 : Forces 14 118 12 [1,6,0,4,0,0,10,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step83955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83956⟩, True.intro⟩, step83957⟩, step83958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24527 : Forces 14 118 11 [1,6,0,4,0,0,10,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45435⟩, True.intro⟩, step45436⟩, step45437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45438⟩, step45439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24528 : Forces 14 118 11 [1,6,0,4,0,0,0,8,9,10,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a86ad22d682a9a2394834518828c2),(385,p 0x1b356a2689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step45440 : Forces 14 118 12 [1,6,0,4,0,0,0,8,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step45441 : Forces 14 118 12 [1,6,11,4,0,0,0,8,9,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45442 : Forces 14 118 12 [1,6,0,4,11,0,0,8,9,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step131405 : Forces 14 118 14 [1,6,0,4,0,11,0,8,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131406 : Forces 14 118 14 [1,6,13,4,0,11,0,8,9,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step131407 : Forces 14 118 14 [1,6,0,4,13,11,0,8,9,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step159964 : Forces 14 118 15 [1,6,0,4,0,11,13,8,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159965 : Forces 14 118 15 [1,6,14,4,0,11,13,8,9,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step180495 : Forces 14 118 17 [1,6,0,4,14,11,13,8,9,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180496 : Forces 14 118 17 [1,6,16,4,14,11,13,8,9,0,10,2,3] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step180497 : Forces 14 118 17 [1,6,0,4,14,11,13,8,9,16,10,2,3] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step173383 : Forces 14 118 16 [1,6,0,4,14,11,13,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step180495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159966 : Forces 14 118 15 [1,6,0,4,14,11,13,8,9,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173383
  decide +kernel

theorem step159967 : Forces 14 118 15 [1,6,0,4,0,11,13,8,9,14,10,2,3] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step131408 : Forces 14 118 14 [1,6,0,4,0,11,13,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step159964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159965⟩, True.intro⟩, step159966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131409 : Forces 14 118 14 [1,6,0,4,0,11,0,8,9,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83960 : Forces 14 118 13 [1,6,0,4,0,11,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131406⟩, True.intro⟩, step131407⟩, True.intro⟩, step131408⟩, True.intro⟩, True.intro⟩, step131409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45443 : Forces 14 118 12 [1,6,0,4,0,11,0,8,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83960
  decide +kernel

theorem step131410 : Forces 14 118 14 [1,6,0,4,0,0,11,8,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step131411 : Forces 14 118 14 [1,6,13,4,0,0,11,8,9,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step131412 : Forces 14 118 14 [1,6,0,4,13,0,11,8,9,0,10,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step159968 : Forces 14 118 15 [1,6,0,4,0,13,11,8,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159969 : Forces 14 118 15 [1,6,14,4,0,13,11,8,9,0,10,2,3] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step180498 : Forces 14 118 17 [1,6,0,4,14,13,11,8,9,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180499 : Forces 14 118 17 [1,6,16,4,14,13,11,8,9,0,10,2,3] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step180500 : Forces 14 118 17 [1,6,0,4,14,13,11,8,9,16,10,2,3] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173384 : Forces 14 118 16 [1,6,0,4,14,13,11,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step180498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159970 : Forces 14 118 15 [1,6,0,4,14,13,11,8,9,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173384
  decide +kernel

theorem step159971 : Forces 14 118 15 [1,6,0,4,0,13,11,8,9,14,10,2,3] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step131413 : Forces 14 118 14 [1,6,0,4,0,13,11,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step159968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159969⟩, True.intro⟩, step159970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131414 : Forces 14 118 14 [1,6,0,4,0,0,11,8,9,13,10,2,3] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step83961 : Forces 14 118 13 [1,6,0,4,0,0,11,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131411⟩, True.intro⟩, step131412⟩, step131413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45444 : Forces 14 118 12 [1,6,0,4,0,0,11,8,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83961
  decide +kernel

theorem step45445 : Forces 14 118 12 [1,6,0,4,0,0,0,8,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step24529 : Forces 14 118 11 [1,6,0,4,0,0,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step45440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45441⟩, True.intro⟩, step45442⟩, step45443⟩, step45444⟩, True.intro⟩, True.intro⟩, step45445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13084 : Forces 14 118 10 [1,6,0,4,0,0,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24524⟩, True.intro⟩, step24525⟩, step24526⟩, step24527⟩, True.intro⟩, True.intro⟩, step24528⟩, step24529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13085 : Forces 14 118 10 [1,6,0,4,0,0,0,8,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

end Pure14L118

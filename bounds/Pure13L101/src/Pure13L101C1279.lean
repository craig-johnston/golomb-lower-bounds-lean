import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37831 : Forces 13 101 9 [1,4,0,7,0,0,3,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step37832 : Forces 13 101 9 [1,4,8,7,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step79497 : Forces 13 101 10 [1,4,0,7,8,0,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79498 : Forces 13 101 10 [1,4,9,7,8,0,3,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79499 : Forces 13 101 10 [1,4,0,7,8,9,3,0,6,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step79500 : Forces 13 101 10 [1,4,0,7,8,0,3,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step79501 : Forces 13 101 10 [1,4,0,7,8,0,3,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step139985 : Forces 13 101 11 [1,4,0,7,8,0,3,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139986 : Forces 13 101 11 [1,4,10,7,8,0,3,0,6,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step310349 : Forces 13 101 13 [1,4,0,7,8,10,3,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310350 : Forces 13 101 13 [1,4,12,7,8,10,3,0,6,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step310351 : Forces 13 101 13 [1,4,0,7,8,10,3,12,6,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310352 : Forces 13 101 13 [1,4,0,7,8,10,3,0,6,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step217386 : Forces 13 101 12 [1,4,0,7,8,10,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step310349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310351⟩, True.intro⟩, step310352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139987 : Forces 13 101 11 [1,4,0,7,8,10,3,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step217386
  decide +kernel

theorem step139988 : Forces 13 101 11 [1,4,0,7,8,0,3,10,6,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310353 : Forces 13 101 13 [1,4,0,7,8,0,3,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310354 : Forces 13 101 13 [1,4,12,7,8,0,3,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step310355 : Forces 13 101 13 [1,4,0,7,8,12,3,0,6,10,9,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step310356 : Forces 13 101 13 [1,4,0,7,8,0,3,12,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217387 : Forces 13 101 12 [1,4,0,7,8,0,3,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step310353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310354⟩, True.intro⟩, True.intro⟩, step310355⟩, True.intro⟩, step310356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139989 : Forces 13 101 11 [1,4,0,7,8,0,3,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step217387
  decide +kernel

theorem step79502 : Forces 13 101 10 [1,4,0,7,8,0,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step139985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139986⟩, True.intro⟩, True.intro⟩, step139987⟩, True.intro⟩, step139988⟩, True.intro⟩, step139989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37833 : Forces 13 101 9 [1,4,0,7,8,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79498⟩, True.intro⟩, True.intro⟩, step79499⟩, True.intro⟩, step79500⟩, True.intro⟩, step79501⟩, step79502⟩, True.intro⟩
  decide +kernel

theorem step37834 : Forces 13 101 9 [1,4,0,7,0,8,3,0,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step79503 : Forces 13 101 10 [1,4,0,7,0,0,3,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step79504 : Forces 13 101 10 [1,4,9,7,0,0,3,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step79505 : Forces 13 101 10 [1,4,0,7,9,0,3,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831439882c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step79506 : Forces 13 101 10 [1,4,0,7,0,9,3,8,6,0,0,2] [] Required := by
  refine priced 9998 [(226,p 0x32c98a48c520628e314626494844718838c2),(38,p 0x32c98a48c520628e29462641482c418820c2),(1019,p 0x65931491e314824418820c2),(396,p 0x62d6)] ?_
  decide +kernel

theorem step79507 : Forces 13 101 10 [1,4,0,7,0,0,3,8,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step79508 : Forces 13 101 10 [1,4,0,7,0,0,3,8,6,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37835 : Forces 13 101 9 [1,4,0,7,0,0,3,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step79503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79504⟩, True.intro⟩, step79505⟩, step79506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79507⟩, step79508⟩, True.intro⟩
  decide +kernel

theorem step37836 : Forces 13 101 9 [1,4,0,7,0,0,3,0,6,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79509 : Forces 13 101 10 [1,4,0,7,0,0,3,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79510 : Forces 13 101 10 [1,4,9,7,0,0,3,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step217388 : Forces 13 101 12 [1,4,0,7,9,0,3,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217389 : Forces 13 101 12 [1,4,11,7,9,0,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310357 : Forces 13 101 13 [1,4,0,7,9,11,3,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310358 : Forces 13 101 13 [1,4,12,7,9,11,3,0,6,0,8,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step310359 : Forces 13 101 13 [1,4,0,7,9,11,3,12,6,0,8,2] [] Required := by
  refine priced 61 [(1,p 0x326292314818a38c518528a44718838c2),(2,p 0x326292314818a38c518528a3c718838c2),(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step310360 : Forces 13 101 13 [1,4,0,7,9,11,3,0,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step217390 : Forces 13 101 12 [1,4,0,7,9,11,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step310357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310359⟩, True.intro⟩, step310360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217391 : Forces 13 101 12 [1,4,0,7,9,0,3,11,6,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310361 : Forces 13 101 13 [1,4,0,7,9,0,3,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310362 : Forces 13 101 13 [1,4,12,7,9,0,3,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step310363 : Forces 13 101 13 [1,4,0,7,9,12,3,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step310364 : Forces 13 101 13 [1,4,0,7,9,0,3,12,6,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217392 : Forces 13 101 12 [1,4,0,7,9,0,3,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step310361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310362⟩, True.intro⟩, True.intro⟩, step310363⟩, True.intro⟩, step310364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139990 : Forces 13 101 11 [1,4,0,7,9,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step217388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217389⟩, True.intro⟩, True.intro⟩, step217390⟩, True.intro⟩, step217391⟩, True.intro⟩, step217392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79511 : Forces 13 101 10 [1,4,0,7,9,0,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139990
  decide +kernel

theorem step217393 : Forces 13 101 12 [1,4,0,7,0,9,3,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381943 : Forces 13 101 14 [1,4,11,7,0,9,3,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381944 : Forces 13 101 14 [1,4,11,7,13,9,3,0,6,0,8,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step381945 : Forces 13 101 14 [1,4,11,7,0,9,3,13,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step381946 : Forces 13 101 14 [1,4,11,7,0,9,3,0,6,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step310365 : Forces 13 101 13 [1,4,11,7,0,9,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step381943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381944⟩, True.intro⟩, True.intro⟩, step381945⟩, True.intro⟩, step381946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217394 : Forces 13 101 12 [1,4,11,7,0,9,3,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step310365
  decide +kernel

theorem step381947 : Forces 13 101 14 [1,4,0,7,11,9,3,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381948 : Forces 13 101 14 [1,4,13,7,11,9,3,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step381949 : Forces 13 101 14 [1,4,0,7,11,9,3,13,6,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step381950 : Forces 13 101 14 [1,4,0,7,11,9,3,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step310366 : Forces 13 101 13 [1,4,0,7,11,9,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step381947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381949⟩, True.intro⟩, step381950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217395 : Forces 13 101 12 [1,4,0,7,11,9,3,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step310366
  decide +kernel

theorem step381951 : Forces 13 101 14 [1,4,0,7,0,9,3,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381952 : Forces 13 101 14 [1,4,13,7,0,9,3,11,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step381953 : Forces 13 101 14 [1,4,0,7,13,9,3,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step381954 : Forces 13 101 14 [1,4,0,7,0,9,3,11,6,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step310367 : Forces 13 101 13 [1,4,0,7,0,9,3,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step381951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381952⟩, True.intro⟩, step381953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217396 : Forces 13 101 12 [1,4,0,7,0,9,3,11,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step310367
  decide +kernel

theorem step381955 : Forces 13 101 14 [1,4,0,7,0,9,3,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381956 : Forces 13 101 14 [1,4,13,7,0,9,3,0,6,11,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step381957 : Forces 13 101 14 [1,4,0,7,13,9,3,0,6,11,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step381958 : Forces 13 101 14 [1,4,0,7,0,9,3,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step310368 : Forces 13 101 13 [1,4,0,7,0,9,3,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step381955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381956⟩, True.intro⟩, step381957⟩, True.intro⟩, True.intro⟩, step381958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217397 : Forces 13 101 12 [1,4,0,7,0,9,3,0,6,11,8,2] [] Required := by
  refine advance 5 7 ?_ step310368
  decide +kernel

theorem step139991 : Forces 13 101 11 [1,4,0,7,0,9,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step217393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217394⟩, True.intro⟩, step217395⟩, True.intro⟩, True.intro⟩, step217396⟩, True.intro⟩, step217397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79512 : Forces 13 101 10 [1,4,0,7,0,9,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139991
  decide +kernel

theorem step217398 : Forces 13 101 12 [1,4,0,7,0,0,3,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step217399 : Forces 13 101 12 [1,4,11,7,0,0,3,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step217400 : Forces 13 101 12 [1,4,0,7,11,0,3,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step381959 : Forces 13 101 14 [1,4,0,7,0,11,3,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381960 : Forces 13 101 14 [1,4,13,7,0,11,3,9,6,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step381961 : Forces 13 101 14 [1,4,0,7,13,11,3,9,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step381962 : Forces 13 101 14 [1,4,0,7,0,11,3,9,6,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step310369 : Forces 13 101 13 [1,4,0,7,0,11,3,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step381959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381960⟩, True.intro⟩, step381961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217401 : Forces 13 101 12 [1,4,0,7,0,11,3,9,6,0,8,2] [] Required := by
  refine advance 6 8 ?_ step310369
  decide +kernel

theorem step217402 : Forces 13 101 12 [1,4,0,7,0,0,3,9,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step139992 : Forces 13 101 11 [1,4,0,7,0,0,3,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step217398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217399⟩, True.intro⟩, step217400⟩, step217401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79513 : Forces 13 101 10 [1,4,0,7,0,0,3,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139992
  decide +kernel

theorem step217403 : Forces 13 101 12 [1,4,0,7,0,0,3,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217404 : Forces 13 101 12 [1,4,11,7,0,0,3,0,6,9,8,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step310370 : Forces 13 101 13 [1,4,0,7,11,0,3,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310371 : Forces 13 101 13 [1,4,12,7,11,0,3,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step310372 : Forces 13 101 13 [1,4,0,7,11,12,3,0,6,9,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step310373 : Forces 13 101 13 [1,4,0,7,11,0,3,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step217405 : Forces 13 101 12 [1,4,0,7,11,0,3,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step310370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310371⟩, True.intro⟩, True.intro⟩, step310372⟩, True.intro⟩, step310373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310374 : Forces 13 101 13 [1,4,0,7,0,11,3,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310375 : Forces 13 101 13 [1,4,12,7,0,11,3,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step310376 : Forces 13 101 13 [1,4,0,7,12,11,3,0,6,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step310377 : Forces 13 101 13 [1,4,0,7,0,11,3,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step217406 : Forces 13 101 12 [1,4,0,7,0,11,3,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step310374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310375⟩, True.intro⟩, step310376⟩, True.intro⟩, True.intro⟩, step310377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217407 : Forces 13 101 12 [1,4,0,7,0,0,3,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step139993 : Forces 13 101 11 [1,4,0,7,0,0,3,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step217403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217404⟩, True.intro⟩, step217405⟩, step217406⟩, True.intro⟩, step217407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79514 : Forces 13 101 10 [1,4,0,7,0,0,3,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step139993
  decide +kernel

theorem step37837 : Forces 13 101 9 [1,4,0,7,0,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step79509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79510⟩, True.intro⟩, step79511⟩, step79512⟩, True.intro⟩, step79513⟩, True.intro⟩, step79514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16948 : Forces 13 101 8 [1,4,0,7,0,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step37831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37832⟩, True.intro⟩, step37833⟩, step37834⟩, True.intro⟩, step37835⟩, True.intro⟩, step37836⟩, step37837⟩, True.intro⟩
  decide +kernel

theorem step37838 : Forces 13 101 9 [1,4,0,0,7,0,3,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79515 : Forces 13 101 10 [1,4,8,0,7,0,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79516 : Forces 13 101 10 [1,4,8,9,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step79517 : Forces 13 101 10 [1,4,8,0,7,9,3,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step79518 : Forces 13 101 10 [1,4,8,0,7,0,3,9,6,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step139994 : Forces 13 101 11 [1,4,8,0,7,0,3,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step139995 : Forces 13 101 11 [1,4,8,10,7,0,3,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step139996 : Forces 13 101 11 [1,4,8,0,7,10,3,0,6,9,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step139997 : Forces 13 101 11 [1,4,8,0,7,0,3,10,6,9,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step139998 : Forces 13 101 11 [1,4,8,0,7,0,3,0,6,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step79519 : Forces 13 101 10 [1,4,8,0,7,0,3,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step139994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139995⟩, True.intro⟩, step139996⟩, True.intro⟩, step139997⟩, True.intro⟩, True.intro⟩, step139998⟩, True.intro⟩
  decide +kernel

theorem step139999 : Forces 13 101 11 [1,4,8,0,7,0,3,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step140000 : Forces 13 101 11 [1,4,8,10,7,0,3,0,6,0,9,2] [] Required := by
  refine priced 10000 [(556,p 0x193149264a0e4473143988),(555,p 0xc94a493250722318a),(1111,p 0xc94a49325071e318a)] ?_
  decide +kernel

theorem step140001 : Forces 13 101 11 [1,4,8,0,7,10,3,0,6,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140002 : Forces 13 101 11 [1,4,8,0,7,0,3,10,6,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140003 : Forces 13 101 11 [1,4,8,0,7,0,3,0,6,10,9,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step79520 : Forces 13 101 10 [1,4,8,0,7,0,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step139999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140000⟩, True.intro⟩, step140001⟩, True.intro⟩, step140002⟩, True.intro⟩, step140003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37839 : Forces 13 101 9 [1,4,8,0,7,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79516⟩, True.intro⟩, step79517⟩, True.intro⟩, step79518⟩, True.intro⟩, step79519⟩, step79520⟩, True.intro⟩
  decide +kernel

theorem step79521 : Forces 13 101 10 [1,4,0,8,7,0,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79522 : Forces 13 101 10 [1,4,9,8,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step79523 : Forces 13 101 10 [1,4,0,8,7,9,3,0,6,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step79524 : Forces 13 101 10 [1,4,0,8,7,0,3,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step79525 : Forces 13 101 10 [1,4,0,8,7,0,3,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step140004 : Forces 13 101 11 [1,4,0,8,7,0,3,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140005 : Forces 13 101 11 [1,4,10,8,7,0,3,0,6,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step310378 : Forces 13 101 13 [1,4,0,8,7,10,3,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310379 : Forces 13 101 13 [1,4,12,8,7,10,3,0,6,0,9,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step310380 : Forces 13 101 13 [1,4,0,8,7,10,3,12,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step420965 : Forces 13 101 15 [1,4,0,8,7,10,3,0,6,12,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420966 : Forces 13 101 15 [1,4,14,8,7,10,3,0,6,12,9,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step420967 : Forces 13 101 15 [1,4,0,8,7,10,3,14,6,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step381963 : Forces 13 101 14 [1,4,0,8,7,10,3,0,6,12,9,2] [] Required := by
  refine splitGap ?_ step420965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310381 : Forces 13 101 13 [1,4,0,8,7,10,3,0,6,12,9,2] [] Required := by
  refine advance 5 7 ?_ step381963
  decide +kernel

theorem step217408 : Forces 13 101 12 [1,4,0,8,7,10,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step310378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310380⟩, True.intro⟩, step310381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140006 : Forces 13 101 11 [1,4,0,8,7,10,3,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step217408
  decide +kernel

theorem step140007 : Forces 13 101 11 [1,4,0,8,7,0,3,10,6,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310382 : Forces 13 101 13 [1,4,0,8,7,0,3,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310383 : Forces 13 101 13 [1,4,12,8,7,0,3,0,6,10,9,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step310384 : Forces 13 101 13 [1,4,0,8,7,12,3,0,6,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310385 : Forces 13 101 13 [1,4,0,8,7,0,3,12,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217409 : Forces 13 101 12 [1,4,0,8,7,0,3,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step310382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310383⟩, True.intro⟩, True.intro⟩, step310384⟩, True.intro⟩, step310385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140008 : Forces 13 101 11 [1,4,0,8,7,0,3,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step217409
  decide +kernel

theorem step79526 : Forces 13 101 10 [1,4,0,8,7,0,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step140004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140005⟩, True.intro⟩, True.intro⟩, step140006⟩, True.intro⟩, step140007⟩, True.intro⟩, step140008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37840 : Forces 13 101 9 [1,4,0,8,7,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79522⟩, True.intro⟩, True.intro⟩, step79523⟩, True.intro⟩, step79524⟩, True.intro⟩, step79525⟩, step79526⟩, True.intro⟩
  decide +kernel

theorem step79527 : Forces 13 101 10 [1,4,0,0,7,8,3,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step79528 : Forces 13 101 10 [1,4,9,0,7,8,3,0,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830941478c41852082902),(834,p 0xcaa529244841c2108),(1666,p 0x325294)] ?_
  decide +kernel

theorem step79529 : Forces 13 101 10 [1,4,0,9,7,8,3,0,6,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step79530 : Forces 13 101 10 [1,4,0,0,7,8,3,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step79531 : Forces 13 101 10 [1,4,0,0,7,8,3,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79532 : Forces 13 101 10 [1,4,0,0,7,8,3,0,6,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37841 : Forces 13 101 9 [1,4,0,0,7,8,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step79527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79528⟩, step79529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79530⟩, True.intro⟩, step79531⟩, step79532⟩, True.intro⟩
  decide +kernel

theorem step37842 : Forces 13 101 9 [1,4,0,0,7,0,3,8,6,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step79533 : Forces 13 101 10 [1,4,0,0,7,0,3,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79534 : Forces 13 101 10 [1,4,9,0,7,0,3,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step140009 : Forces 13 101 11 [1,4,0,9,7,0,3,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140010 : Forces 13 101 11 [1,4,10,9,7,0,3,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step140011 : Forces 13 101 11 [1,4,0,9,7,10,3,0,6,8,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step140012 : Forces 13 101 11 [1,4,0,9,7,0,3,10,6,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step217410 : Forces 13 101 12 [1,4,0,9,7,0,3,0,6,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217411 : Forces 13 101 12 [1,4,11,9,7,0,3,0,6,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step217412 : Forces 13 101 12 [1,4,0,9,7,11,3,0,6,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step217413 : Forces 13 101 12 [1,4,0,9,7,0,3,11,6,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step140013 : Forces 13 101 11 [1,4,0,9,7,0,3,0,6,8,10,2] [] Required := by
  refine splitGap ?_ step217410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217411⟩, True.intro⟩, True.intro⟩, step217412⟩, True.intro⟩, step217413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79535 : Forces 13 101 10 [1,4,0,9,7,0,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step140009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140010⟩, True.intro⟩, True.intro⟩, step140011⟩, True.intro⟩, step140012⟩, True.intro⟩, True.intro⟩, step140013⟩, True.intro⟩
  decide +kernel

theorem step140014 : Forces 13 101 11 [1,4,0,0,7,9,3,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step140015 : Forces 13 101 11 [1,4,10,0,7,9,3,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step217414 : Forces 13 101 12 [1,4,0,10,7,9,3,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step217415 : Forces 13 101 12 [1,4,11,10,7,9,3,0,6,8,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step217416 : Forces 13 101 12 [1,4,0,10,7,9,3,11,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step217417 : Forces 13 101 12 [1,4,0,10,7,9,3,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step140016 : Forces 13 101 11 [1,4,0,10,7,9,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step217414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217416⟩, True.intro⟩, True.intro⟩, step217417⟩, True.intro⟩
  decide +kernel

theorem step140017 : Forces 13 101 11 [1,4,0,0,7,9,3,10,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step140018 : Forces 13 101 11 [1,4,0,0,7,9,3,0,6,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79536 : Forces 13 101 10 [1,4,0,0,7,9,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step140014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140015⟩, step140016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140017⟩, True.intro⟩, True.intro⟩, step140018⟩, True.intro⟩
  decide +kernel

theorem step79537 : Forces 13 101 10 [1,4,0,0,7,0,3,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140019 : Forces 13 101 11 [1,4,0,0,7,0,3,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140020 : Forces 13 101 11 [1,4,10,0,7,0,3,0,6,8,9,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step140021 : Forces 13 101 11 [1,4,0,10,7,0,3,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140022 : Forces 13 101 11 [1,4,0,0,7,10,3,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step140023 : Forces 13 101 11 [1,4,0,0,7,0,3,10,6,8,9,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step79538 : Forces 13 101 10 [1,4,0,0,7,0,3,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step140019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140020⟩, step140021⟩, True.intro⟩, step140022⟩, True.intro⟩, step140023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37843 : Forces 13 101 9 [1,4,0,0,7,0,3,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step79533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79534⟩, step79535⟩, True.intro⟩, step79536⟩, True.intro⟩, step79537⟩, True.intro⟩, True.intro⟩, step79538⟩, True.intro⟩
  decide +kernel

theorem step79539 : Forces 13 101 10 [1,4,0,0,7,0,3,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217418 : Forces 13 101 12 [1,4,9,0,7,0,3,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step217419 : Forces 13 101 12 [1,4,9,11,7,0,3,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step217420 : Forces 13 101 12 [1,4,9,0,7,11,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217421 : Forces 13 101 12 [1,4,9,0,7,0,3,11,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step310386 : Forces 13 101 13 [1,4,9,0,7,0,3,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310387 : Forces 13 101 13 [1,4,9,12,7,0,3,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310388 : Forces 13 101 13 [1,4,9,0,7,12,3,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310389 : Forces 13 101 13 [1,4,9,0,7,0,3,12,6,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217422 : Forces 13 101 12 [1,4,9,0,7,0,3,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step310386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310387⟩, True.intro⟩, step310388⟩, True.intro⟩, step310389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140024 : Forces 13 101 11 [1,4,9,0,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step217418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217419⟩, True.intro⟩, step217420⟩, True.intro⟩, step217421⟩, True.intro⟩, step217422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79540 : Forces 13 101 10 [1,4,9,0,7,0,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140024
  decide +kernel

theorem step217423 : Forces 13 101 12 [1,4,0,9,7,0,3,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217424 : Forces 13 101 12 [1,4,11,9,7,0,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310390 : Forces 13 101 13 [1,4,0,9,7,11,3,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310391 : Forces 13 101 13 [1,4,12,9,7,11,3,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step310392 : Forces 13 101 13 [1,4,0,9,7,11,3,12,6,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310393 : Forces 13 101 13 [1,4,0,9,7,11,3,0,6,12,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step217425 : Forces 13 101 12 [1,4,0,9,7,11,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step310390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310392⟩, True.intro⟩, step310393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217426 : Forces 13 101 12 [1,4,0,9,7,0,3,11,6,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310394 : Forces 13 101 13 [1,4,0,9,7,0,3,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310395 : Forces 13 101 13 [1,4,12,9,7,0,3,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step310396 : Forces 13 101 13 [1,4,0,9,7,12,3,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step310397 : Forces 13 101 13 [1,4,0,9,7,0,3,12,6,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217427 : Forces 13 101 12 [1,4,0,9,7,0,3,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step310394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310395⟩, True.intro⟩, True.intro⟩, step310396⟩, True.intro⟩, step310397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140025 : Forces 13 101 11 [1,4,0,9,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step217423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217424⟩, True.intro⟩, True.intro⟩, step217425⟩, True.intro⟩, step217426⟩, True.intro⟩, step217427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79541 : Forces 13 101 10 [1,4,0,9,7,0,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140025
  decide +kernel

theorem step217428 : Forces 13 101 12 [1,4,0,0,7,9,3,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step217429 : Forces 13 101 12 [1,4,11,0,7,9,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step381964 : Forces 13 101 14 [1,4,0,11,7,9,3,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381965 : Forces 13 101 14 [1,4,13,11,7,9,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step381966 : Forces 13 101 14 [1,4,0,11,7,9,3,13,6,0,8,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step381967 : Forces 13 101 14 [1,4,0,11,7,9,3,0,6,13,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step310398 : Forces 13 101 13 [1,4,0,11,7,9,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step381964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381966⟩, True.intro⟩, step381967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217430 : Forces 13 101 12 [1,4,0,11,7,9,3,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step310398
  decide +kernel

theorem step217431 : Forces 13 101 12 [1,4,0,0,7,9,3,11,6,0,8,2] [] Required := by
  refine priced 10008 [(455,p 0xc98a48c520628e314614a2933c718838c2),(909,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step217432 : Forces 13 101 12 [1,4,0,0,7,9,3,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step140026 : Forces 13 101 11 [1,4,0,0,7,9,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step217428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217429⟩, step217430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217431⟩, True.intro⟩, step217432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79542 : Forces 13 101 10 [1,4,0,0,7,9,3,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140026
  decide +kernel

theorem step217433 : Forces 13 101 12 [1,4,0,0,7,0,3,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step217434 : Forces 13 101 12 [1,4,11,0,7,0,3,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step217435 : Forces 13 101 12 [1,4,0,11,7,0,3,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step217436 : Forces 13 101 12 [1,4,0,0,7,11,3,9,6,0,8,2] [] Required := by
  refine collision 4 6 6 9 18 ?_
  decide +kernel

theorem step217437 : Forces 13 101 12 [1,4,0,0,7,0,3,9,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140027 : Forces 13 101 11 [1,4,0,0,7,0,3,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step217433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217434⟩, step217435⟩, True.intro⟩, step217436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79543 : Forces 13 101 10 [1,4,0,0,7,0,3,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step140027
  decide +kernel

theorem step217438 : Forces 13 101 12 [1,4,0,0,7,0,3,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217439 : Forces 13 101 12 [1,4,11,0,7,0,3,0,6,9,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step310399 : Forces 13 101 13 [1,4,0,11,7,0,3,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310400 : Forces 13 101 13 [1,4,12,11,7,0,3,0,6,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310401 : Forces 13 101 13 [1,4,0,11,7,12,3,0,6,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step310402 : Forces 13 101 13 [1,4,0,11,7,0,3,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step217440 : Forces 13 101 12 [1,4,0,11,7,0,3,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step310399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310400⟩, True.intro⟩, True.intro⟩, step310401⟩, True.intro⟩, step310402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310403 : Forces 13 101 13 [1,4,0,0,7,11,3,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step310404 : Forces 13 101 13 [1,4,12,0,7,11,3,0,6,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310405 : Forces 13 101 13 [1,4,0,12,7,11,3,0,6,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step310406 : Forces 13 101 13 [1,4,0,0,7,11,3,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step217441 : Forces 13 101 12 [1,4,0,0,7,11,3,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step310403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310404⟩, step310405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217442 : Forces 13 101 12 [1,4,0,0,7,0,3,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step140028 : Forces 13 101 11 [1,4,0,0,7,0,3,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step217438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217439⟩, step217440⟩, True.intro⟩, step217441⟩, True.intro⟩, step217442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79544 : Forces 13 101 10 [1,4,0,0,7,0,3,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step140028
  decide +kernel

theorem step37844 : Forces 13 101 9 [1,4,0,0,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step79539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79540⟩, step79541⟩, True.intro⟩, step79542⟩, True.intro⟩, step79543⟩, True.intro⟩, step79544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16949 : Forces 13 101 8 [1,4,0,0,7,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step37838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37839⟩, step37840⟩, True.intro⟩, step37841⟩, True.intro⟩, step37842⟩, True.intro⟩, step37843⟩, step37844⟩, True.intro⟩
  decide +kernel

end Pure13L101

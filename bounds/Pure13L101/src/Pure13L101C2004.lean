import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96920 : Forces 13 101 10 [3,1,0,0,6,0,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step96921 : Forces 13 101 10 [3,1,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a523c63182108)] ?_
  decide +kernel

theorem step162138 : Forces 13 101 11 [3,1,0,9,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step162139 : Forces 13 101 11 [3,1,10,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step247553 : Forces 13 101 12 [3,1,0,9,6,10,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247554 : Forces 13 101 12 [3,1,11,9,6,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step344046 : Forces 13 101 13 [3,1,0,9,6,10,11,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344047 : Forces 13 101 13 [3,1,12,9,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step401518 : Forces 13 101 14 [3,1,0,9,6,10,11,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401519 : Forces 13 101 14 [3,1,13,9,6,10,11,8,12,0,5,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step401520 : Forces 13 101 14 [3,1,0,9,6,10,11,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344048 : Forces 13 101 13 [3,1,0,9,6,10,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step401518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344049 : Forces 13 101 13 [3,1,0,9,6,10,11,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247555 : Forces 13 101 12 [3,1,0,9,6,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344048⟩, step344049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344050 : Forces 13 101 13 [3,1,0,9,6,10,0,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344051 : Forces 13 101 13 [3,1,12,9,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401521 : Forces 13 101 14 [3,1,0,9,6,10,12,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401522 : Forces 13 101 14 [3,1,13,9,6,10,12,8,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step401523 : Forces 13 101 14 [3,1,0,9,6,10,12,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344052 : Forces 13 101 13 [3,1,0,9,6,10,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step401521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344053 : Forces 13 101 13 [3,1,0,9,6,10,0,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247556 : Forces 13 101 12 [3,1,0,9,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344052⟩, True.intro⟩, True.intro⟩, step344053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247557 : Forces 13 101 12 [3,1,0,9,6,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162140 : Forces 13 101 11 [3,1,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247555⟩, True.intro⟩, step247556⟩, step247557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247558 : Forces 13 101 12 [3,1,0,9,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247559 : Forces 13 101 12 [3,1,11,9,6,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step344054 : Forces 13 101 13 [3,1,0,9,6,11,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344055 : Forces 13 101 13 [3,1,12,9,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step401524 : Forces 13 101 14 [3,1,0,9,6,11,10,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401525 : Forces 13 101 14 [3,1,13,9,6,11,10,8,12,0,5,2] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step401526 : Forces 13 101 14 [3,1,0,9,6,11,10,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344056 : Forces 13 101 13 [3,1,0,9,6,11,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step401524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344057 : Forces 13 101 13 [3,1,0,9,6,11,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247560 : Forces 13 101 12 [3,1,0,9,6,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344056⟩, step344057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344058 : Forces 13 101 13 [3,1,0,9,6,0,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344059 : Forces 13 101 13 [3,1,12,9,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step344060 : Forces 13 101 13 [3,1,0,9,6,12,10,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step344061 : Forces 13 101 13 [3,1,0,9,6,0,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247561 : Forces 13 101 12 [3,1,0,9,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344059⟩, True.intro⟩, True.intro⟩, step344060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247562 : Forces 13 101 12 [3,1,0,9,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162141 : Forces 13 101 11 [3,1,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247559⟩, True.intro⟩, True.intro⟩, step247560⟩, True.intro⟩, True.intro⟩, step247561⟩, step247562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247563 : Forces 13 101 12 [3,1,0,9,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247564 : Forces 13 101 12 [3,1,11,9,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step344062 : Forces 13 101 13 [3,1,0,9,6,11,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344063 : Forces 13 101 13 [3,1,12,9,6,11,0,8,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401527 : Forces 13 101 14 [3,1,0,9,6,11,12,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401528 : Forces 13 101 14 [3,1,13,9,6,11,12,8,10,0,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step401529 : Forces 13 101 14 [3,1,0,9,6,11,12,8,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344064 : Forces 13 101 13 [3,1,0,9,6,11,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step401527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344065 : Forces 13 101 13 [3,1,0,9,6,11,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247565 : Forces 13 101 12 [3,1,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344064⟩, True.intro⟩, True.intro⟩, step344065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344066 : Forces 13 101 13 [3,1,0,9,6,0,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344067 : Forces 13 101 13 [3,1,12,9,6,0,11,8,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step344068 : Forces 13 101 13 [3,1,0,9,6,12,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step344069 : Forces 13 101 13 [3,1,0,9,6,0,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247566 : Forces 13 101 12 [3,1,0,9,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344067⟩, True.intro⟩, True.intro⟩, step344068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247567 : Forces 13 101 12 [3,1,0,9,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162142 : Forces 13 101 11 [3,1,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247564⟩, True.intro⟩, True.intro⟩, step247565⟩, step247566⟩, True.intro⟩, True.intro⟩, step247567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162143 : Forces 13 101 11 [3,1,0,9,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96922 : Forces 13 101 10 [3,1,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162139⟩, True.intro⟩, True.intro⟩, step162140⟩, step162141⟩, True.intro⟩, step162142⟩, step162143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162144 : Forces 13 101 11 [3,1,0,0,6,9,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step162145 : Forces 13 101 11 [3,1,10,0,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step247568 : Forces 13 101 12 [3,1,0,10,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247569 : Forces 13 101 12 [3,1,11,10,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344070 : Forces 13 101 13 [3,1,0,10,6,9,11,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344071 : Forces 13 101 13 [3,1,12,10,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step344072 : Forces 13 101 13 [3,1,0,10,6,9,11,8,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step344073 : Forces 13 101 13 [3,1,0,10,6,9,11,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247570 : Forces 13 101 12 [3,1,0,10,6,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344072⟩, step344073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344074 : Forces 13 101 13 [3,1,0,10,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344075 : Forces 13 101 13 [3,1,12,10,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step401530 : Forces 13 101 14 [3,1,0,10,6,9,12,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401531 : Forces 13 101 14 [3,1,13,10,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step401532 : Forces 13 101 14 [3,1,0,10,6,9,12,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344076 : Forces 13 101 13 [3,1,0,10,6,9,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step401530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344077 : Forces 13 101 13 [3,1,0,10,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247571 : Forces 13 101 12 [3,1,0,10,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344076⟩, True.intro⟩, True.intro⟩, step344077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247572 : Forces 13 101 12 [3,1,0,10,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162146 : Forces 13 101 11 [3,1,0,10,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247570⟩, True.intro⟩, step247571⟩, step247572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247573 : Forces 13 101 12 [3,1,0,0,6,9,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247574 : Forces 13 101 12 [3,1,11,0,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344078 : Forces 13 101 13 [3,1,0,11,6,9,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344079 : Forces 13 101 13 [3,1,12,11,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step401533 : Forces 13 101 14 [3,1,0,11,6,9,10,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401534 : Forces 13 101 14 [3,1,13,11,6,9,10,8,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step401535 : Forces 13 101 14 [3,1,0,11,6,9,10,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344080 : Forces 13 101 13 [3,1,0,11,6,9,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step401533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344081 : Forces 13 101 13 [3,1,0,11,6,9,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247575 : Forces 13 101 12 [3,1,0,11,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344080⟩, step344081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247576 : Forces 13 101 12 [3,1,0,0,6,9,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247577 : Forces 13 101 12 [3,1,0,0,6,9,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162147 : Forces 13 101 11 [3,1,0,0,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247574⟩, step247575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247576⟩, step247577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247578 : Forces 13 101 12 [3,1,0,0,6,9,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247579 : Forces 13 101 12 [3,1,11,0,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344082 : Forces 13 101 13 [3,1,0,11,6,9,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344083 : Forces 13 101 13 [3,1,12,11,6,9,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step401536 : Forces 13 101 14 [3,1,0,11,6,9,12,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401537 : Forces 13 101 14 [3,1,13,11,6,9,12,8,10,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step401538 : Forces 13 101 14 [3,1,0,11,6,9,12,8,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344084 : Forces 13 101 13 [3,1,0,11,6,9,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step401536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344085 : Forces 13 101 13 [3,1,0,11,6,9,0,8,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247580 : Forces 13 101 12 [3,1,0,11,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344084⟩, True.intro⟩, True.intro⟩, step344085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344086 : Forces 13 101 13 [3,1,0,0,6,9,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431061 : Forces 13 101 15 [3,1,12,0,6,9,11,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431062 : Forces 13 101 15 [3,1,12,14,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431063 : Forces 13 101 15 [3,1,12,0,6,9,11,8,10,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step401539 : Forces 13 101 14 [3,1,12,0,6,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step431061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344087 : Forces 13 101 13 [3,1,12,0,6,9,11,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401539
  decide +kernel

theorem step344088 : Forces 13 101 13 [3,1,0,12,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step344089 : Forces 13 101 13 [3,1,0,0,6,9,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247581 : Forces 13 101 12 [3,1,0,0,6,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step344086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344087⟩, step344088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247582 : Forces 13 101 12 [3,1,0,0,6,9,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162148 : Forces 13 101 11 [3,1,0,0,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247579⟩, step247580⟩, True.intro⟩, True.intro⟩, step247581⟩, True.intro⟩, True.intro⟩, step247582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162149 : Forces 13 101 11 [3,1,0,0,6,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96923 : Forces 13 101 10 [3,1,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162145⟩, step162146⟩, True.intro⟩, True.intro⟩, step162147⟩, True.intro⟩, step162148⟩, step162149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162150 : Forces 13 101 11 [3,1,0,0,6,0,9,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step344090 : Forces 13 101 13 [3,1,10,0,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step344091 : Forces 13 101 13 [3,1,10,12,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step401540 : Forces 13 101 14 [3,1,10,0,6,12,9,8,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step401541 : Forces 13 101 14 [3,1,10,13,6,12,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step401542 : Forces 13 101 14 [3,1,10,0,6,12,9,8,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401543 : Forces 13 101 14 [3,1,10,0,6,12,9,8,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344092 : Forces 13 101 13 [3,1,10,0,6,12,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step401540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401542⟩, step401543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401544 : Forces 13 101 14 [3,1,10,0,6,0,9,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401545 : Forces 13 101 14 [3,1,10,13,6,0,9,8,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step444030 : Forces 13 101 16 [3,1,10,0,6,13,9,8,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444031 : Forces 13 101 16 [3,1,10,15,6,13,9,8,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444032 : Forces 13 101 16 [3,1,10,0,6,13,9,8,12,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step431064 : Forces 13 101 15 [3,1,10,0,6,13,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step444030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401546 : Forces 13 101 14 [3,1,10,0,6,13,9,8,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431064
  decide +kernel

theorem step401547 : Forces 13 101 14 [3,1,10,0,6,0,9,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344093 : Forces 13 101 13 [3,1,10,0,6,0,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step401544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401545⟩, True.intro⟩, step401546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344094 : Forces 13 101 13 [3,1,10,0,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step247583 : Forces 13 101 12 [3,1,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step344090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344091⟩, True.intro⟩, step344092⟩, True.intro⟩, True.intro⟩, step344093⟩, step344094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162151 : Forces 13 101 11 [3,1,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step247583
  decide +kernel

theorem step247584 : Forces 13 101 12 [3,1,0,10,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step247585 : Forces 13 101 12 [3,1,11,10,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step247586 : Forces 13 101 12 [3,1,0,10,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step344095 : Forces 13 101 13 [3,1,0,10,6,0,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344096 : Forces 13 101 13 [3,1,12,10,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step344097 : Forces 13 101 13 [3,1,0,10,6,12,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344098 : Forces 13 101 13 [3,1,0,10,6,0,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247587 : Forces 13 101 12 [3,1,0,10,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step344095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344096⟩, True.intro⟩, True.intro⟩, step344097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247588 : Forces 13 101 12 [3,1,0,10,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162152 : Forces 13 101 11 [3,1,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247585⟩, True.intro⟩, True.intro⟩, step247586⟩, True.intro⟩, True.intro⟩, step247587⟩, step247588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247589 : Forces 13 101 12 [3,1,0,0,6,10,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step401548 : Forces 13 101 14 [3,1,11,0,6,10,9,8,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step401549 : Forces 13 101 14 [3,1,11,13,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step431065 : Forces 13 101 15 [3,1,11,0,6,10,9,8,13,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431066 : Forces 13 101 15 [3,1,11,14,6,10,9,8,13,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431067 : Forces 13 101 15 [3,1,11,0,6,10,9,8,13,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step401550 : Forces 13 101 14 [3,1,11,0,6,10,9,8,13,0,5,2] [] Required := by
  refine splitGap ?_ step431065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401551 : Forces 13 101 14 [3,1,11,0,6,10,9,8,0,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step344099 : Forces 13 101 13 [3,1,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step401548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401550⟩, step401551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247590 : Forces 13 101 12 [3,1,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344099
  decide +kernel

theorem step247591 : Forces 13 101 12 [3,1,0,11,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step247592 : Forces 13 101 12 [3,1,0,0,6,10,9,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247593 : Forces 13 101 12 [3,1,0,0,6,10,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162153 : Forces 13 101 11 [3,1,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step247589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247590⟩, step247591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247592⟩, step247593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247594 : Forces 13 101 12 [3,1,0,0,6,0,9,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step401552 : Forces 13 101 14 [3,1,11,0,6,0,9,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step431068 : Forces 13 101 15 [3,1,11,13,6,0,9,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step431069 : Forces 13 101 15 [3,1,11,13,6,14,9,8,10,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step431070 : Forces 13 101 15 [3,1,11,13,6,0,9,8,10,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step401553 : Forces 13 101 14 [3,1,11,13,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step431068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431071 : Forces 13 101 15 [3,1,11,0,6,13,9,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449085 : Forces 13 101 17 [3,1,11,14,6,13,9,8,10,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449086 : Forces 13 101 17 [3,1,11,14,6,13,9,8,10,16,5,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step444033 : Forces 13 101 16 [3,1,11,14,6,13,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step449085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431072 : Forces 13 101 15 [3,1,11,14,6,13,9,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step444033
  decide +kernel

theorem step431073 : Forces 13 101 15 [3,1,11,0,6,13,9,8,10,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step401554 : Forces 13 101 14 [3,1,11,0,6,13,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step431071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401555 : Forces 13 101 14 [3,1,11,0,6,0,9,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step344100 : Forces 13 101 13 [3,1,11,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step401552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401553⟩, True.intro⟩, step401554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247595 : Forces 13 101 12 [3,1,11,0,6,0,9,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344100
  decide +kernel

theorem step247596 : Forces 13 101 12 [3,1,0,11,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step247597 : Forces 13 101 12 [3,1,0,0,6,11,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step247598 : Forces 13 101 12 [3,1,0,0,6,0,9,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162154 : Forces 13 101 11 [3,1,0,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step247594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247595⟩, step247596⟩, True.intro⟩, step247597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162155 : Forces 13 101 11 [3,1,0,0,6,0,9,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step96924 : Forces 13 101 10 [3,1,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step162150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162151⟩, step162152⟩, True.intro⟩, step162153⟩, True.intro⟩, True.intro⟩, step162154⟩, step162155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162156 : Forces 13 101 11 [3,1,0,0,6,0,0,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step344101 : Forces 13 101 13 [3,1,10,0,6,0,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step344102 : Forces 13 101 13 [3,1,10,12,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step401556 : Forces 13 101 14 [3,1,10,0,6,12,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step401557 : Forces 13 101 14 [3,1,10,13,6,12,0,8,9,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904c839839ca),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step444034 : Forces 13 101 16 [3,1,10,0,6,12,13,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444035 : Forces 13 101 16 [3,1,10,15,6,12,13,8,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444036 : Forces 13 101 16 [3,1,10,0,6,12,13,8,9,15,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step431074 : Forces 13 101 15 [3,1,10,0,6,12,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401558 : Forces 13 101 14 [3,1,10,0,6,12,13,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431074
  decide +kernel

theorem step401559 : Forces 13 101 14 [3,1,10,0,6,12,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344103 : Forces 13 101 13 [3,1,10,0,6,12,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401557⟩, True.intro⟩, True.intro⟩, step401558⟩, True.intro⟩, True.intro⟩, step401559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401560 : Forces 13 101 14 [3,1,10,0,6,0,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401561 : Forces 13 101 14 [3,1,10,13,6,0,12,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step444037 : Forces 13 101 16 [3,1,10,0,6,13,12,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444038 : Forces 13 101 16 [3,1,10,15,6,13,12,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444039 : Forces 13 101 16 [3,1,10,0,6,13,12,8,9,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431075 : Forces 13 101 15 [3,1,10,0,6,13,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step444037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401562 : Forces 13 101 14 [3,1,10,0,6,13,12,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431075
  decide +kernel

theorem step401563 : Forces 13 101 14 [3,1,10,0,6,0,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344104 : Forces 13 101 13 [3,1,10,0,6,0,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401561⟩, True.intro⟩, step401562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344105 : Forces 13 101 13 [3,1,10,0,6,0,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247599 : Forces 13 101 12 [3,1,10,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step344101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344102⟩, True.intro⟩, step344103⟩, step344104⟩, True.intro⟩, True.intro⟩, step344105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162157 : Forces 13 101 11 [3,1,10,0,6,0,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step247599
  decide +kernel

theorem step247600 : Forces 13 101 12 [3,1,0,10,6,0,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247601 : Forces 13 101 12 [3,1,11,10,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step247602 : Forces 13 101 12 [3,1,0,10,6,11,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step344106 : Forces 13 101 13 [3,1,0,10,6,0,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344107 : Forces 13 101 13 [3,1,12,10,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step344108 : Forces 13 101 13 [3,1,0,10,6,12,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344109 : Forces 13 101 13 [3,1,0,10,6,0,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247603 : Forces 13 101 12 [3,1,0,10,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step344106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344107⟩, True.intro⟩, True.intro⟩, step344108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247604 : Forces 13 101 12 [3,1,0,10,6,0,0,8,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162158 : Forces 13 101 11 [3,1,0,10,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step247600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247601⟩, True.intro⟩, True.intro⟩, step247602⟩, step247603⟩, True.intro⟩, True.intro⟩, step247604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247605 : Forces 13 101 12 [3,1,0,0,6,10,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step401564 : Forces 13 101 14 [3,1,11,0,6,10,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431076 : Forces 13 101 15 [3,1,11,13,6,10,0,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431077 : Forces 13 101 15 [3,1,11,13,6,10,14,8,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step431078 : Forces 13 101 15 [3,1,11,13,6,10,0,8,9,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step401565 : Forces 13 101 14 [3,1,11,13,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431077⟩, True.intro⟩, True.intro⟩, step431078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431079 : Forces 13 101 15 [3,1,11,0,6,10,13,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431080 : Forces 13 101 15 [3,1,11,14,6,10,13,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431081 : Forces 13 101 15 [3,1,11,0,6,10,13,8,9,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step401566 : Forces 13 101 14 [3,1,11,0,6,10,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401567 : Forces 13 101 14 [3,1,11,0,6,10,0,8,9,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step344110 : Forces 13 101 13 [3,1,11,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401565⟩, True.intro⟩, True.intro⟩, step401566⟩, True.intro⟩, True.intro⟩, step401567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247606 : Forces 13 101 12 [3,1,11,0,6,10,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344110
  decide +kernel

theorem step247607 : Forces 13 101 12 [3,1,0,11,6,10,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step344111 : Forces 13 101 13 [3,1,0,0,6,10,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344112 : Forces 13 101 13 [3,1,12,0,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344113 : Forces 13 101 13 [3,1,0,12,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344114 : Forces 13 101 13 [3,1,0,0,6,10,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247608 : Forces 13 101 12 [3,1,0,0,6,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step344111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344112⟩, step344113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247609 : Forces 13 101 12 [3,1,0,0,6,10,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162159 : Forces 13 101 11 [3,1,0,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step247605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247606⟩, step247607⟩, True.intro⟩, True.intro⟩, step247608⟩, True.intro⟩, True.intro⟩, step247609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247610 : Forces 13 101 12 [3,1,0,0,6,0,10,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step401568 : Forces 13 101 14 [3,1,11,0,6,0,10,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step431082 : Forces 13 101 15 [3,1,11,13,6,0,10,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step431083 : Forces 13 101 15 [3,1,11,13,6,14,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step431084 : Forces 13 101 15 [3,1,11,13,6,0,10,8,9,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step401569 : Forces 13 101 14 [3,1,11,13,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431085 : Forces 13 101 15 [3,1,11,0,6,13,10,8,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431086 : Forces 13 101 15 [3,1,11,14,6,13,10,8,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step431087 : Forces 13 101 15 [3,1,11,0,6,13,10,8,9,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step401570 : Forces 13 101 14 [3,1,11,0,6,13,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step431085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401571 : Forces 13 101 14 [3,1,11,0,6,0,10,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step344115 : Forces 13 101 13 [3,1,11,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step401568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401569⟩, True.intro⟩, step401570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247611 : Forces 13 101 12 [3,1,11,0,6,0,10,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344115
  decide +kernel

theorem step247612 : Forces 13 101 12 [3,1,0,11,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step247613 : Forces 13 101 12 [3,1,0,0,6,11,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step247614 : Forces 13 101 12 [3,1,0,0,6,0,10,8,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step162160 : Forces 13 101 11 [3,1,0,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step247610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247611⟩, step247612⟩, True.intro⟩, step247613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162161 : Forces 13 101 11 [3,1,0,0,6,0,0,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step96925 : Forces 13 101 10 [3,1,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step162156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162157⟩, step162158⟩, True.intro⟩, step162159⟩, step162160⟩, True.intro⟩, True.intro⟩, step162161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162162 : Forces 13 101 11 [3,1,0,0,6,0,0,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step162163 : Forces 13 101 11 [3,1,10,0,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step162164 : Forces 13 101 11 [3,1,0,10,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step162165 : Forces 13 101 11 [3,1,0,0,6,10,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step247615 : Forces 13 101 12 [3,1,0,0,6,0,10,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step247616 : Forces 13 101 12 [3,1,11,0,6,0,10,8,0,9,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a503c63142908),(1,p 0x99294063182908),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step344116 : Forces 13 101 13 [3,1,0,11,6,0,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step344117 : Forces 13 101 13 [3,1,12,11,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344118 : Forces 13 101 13 [3,1,0,11,6,12,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step401572 : Forces 13 101 14 [3,1,0,11,6,0,10,8,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401573 : Forces 13 101 14 [3,1,13,11,6,0,10,8,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401574 : Forces 13 101 14 [3,1,0,11,6,13,10,8,12,9,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step344119 : Forces 13 101 13 [3,1,0,11,6,0,10,8,12,9,5,2] [] Required := by
  refine splitGap ?_ step401572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401573⟩, True.intro⟩, True.intro⟩, step401574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247617 : Forces 13 101 12 [3,1,0,11,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step344116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344117⟩, True.intro⟩, True.intro⟩, step344118⟩, True.intro⟩, True.intro⟩, step344119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344120 : Forces 13 101 13 [3,1,0,0,6,11,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344121 : Forces 13 101 13 [3,1,12,0,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344122 : Forces 13 101 13 [3,1,0,12,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step344123 : Forces 13 101 13 [3,1,0,0,6,11,10,8,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step247618 : Forces 13 101 12 [3,1,0,0,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step344120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344121⟩, step344122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344124 : Forces 13 101 13 [3,1,0,0,6,0,10,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step344125 : Forces 13 101 13 [3,1,12,0,6,0,10,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344126 : Forces 13 101 13 [3,1,0,12,6,0,10,8,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step344127 : Forces 13 101 13 [3,1,0,0,6,12,10,8,11,9,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step247619 : Forces 13 101 12 [3,1,0,0,6,0,10,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step344124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344125⟩, step344126⟩, True.intro⟩, step344127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162166 : Forces 13 101 11 [3,1,0,0,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step247615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247616⟩, step247617⟩, True.intro⟩, step247618⟩, True.intro⟩, True.intro⟩, step247619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247620 : Forces 13 101 12 [3,1,0,0,6,0,0,8,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step247621 : Forces 13 101 12 [3,1,11,0,6,0,0,8,10,9,5,2] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step344128 : Forces 13 101 13 [3,1,0,11,6,0,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step344129 : Forces 13 101 13 [3,1,12,11,6,0,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344130 : Forces 13 101 13 [3,1,0,11,6,12,0,8,10,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step401575 : Forces 13 101 14 [3,1,0,11,6,0,12,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401576 : Forces 13 101 14 [3,1,13,11,6,0,12,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401577 : Forces 13 101 14 [3,1,0,11,6,13,12,8,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344131 : Forces 13 101 13 [3,1,0,11,6,0,12,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step401575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401576⟩, True.intro⟩, True.intro⟩, step401577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247622 : Forces 13 101 12 [3,1,0,11,6,0,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step344128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344129⟩, True.intro⟩, True.intro⟩, step344130⟩, step344131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344132 : Forces 13 101 13 [3,1,0,0,6,11,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344133 : Forces 13 101 13 [3,1,12,0,6,11,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344134 : Forces 13 101 13 [3,1,0,12,6,11,0,8,10,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step401578 : Forces 13 101 14 [3,1,0,0,6,11,12,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step401579 : Forces 13 101 14 [3,1,13,0,6,11,12,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401580 : Forces 13 101 14 [3,1,0,13,6,11,12,8,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step344135 : Forces 13 101 13 [3,1,0,0,6,11,12,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step401578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401579⟩, step401580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247623 : Forces 13 101 12 [3,1,0,0,6,11,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step344132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344133⟩, step344134⟩, True.intro⟩, True.intro⟩, step344135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247624 : Forces 13 101 12 [3,1,0,0,6,0,11,8,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162167 : Forces 13 101 11 [3,1,0,0,6,0,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step247620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247621⟩, step247622⟩, True.intro⟩, step247623⟩, step247624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96926 : Forces 13 101 10 [3,1,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step162162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162163⟩, step162164⟩, True.intro⟩, step162165⟩, step162166⟩, True.intro⟩, step162167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47204 : Forces 13 101 9 [3,1,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step96920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96921⟩, step96922⟩, True.intro⟩, step96923⟩, step96924⟩, True.intro⟩, step96925⟩, step96926⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

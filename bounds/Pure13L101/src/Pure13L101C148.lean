import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24083 : Forces 13 101 9 [1,2,0,0,0,7,0,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24084 : Forces 13 101 9 [1,2,8,0,0,7,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53934 : Forces 13 101 10 [1,2,0,8,0,7,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53935 : Forces 13 101 10 [1,2,9,8,0,7,0,5,0,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step170432 : Forces 13 101 12 [1,2,0,8,9,7,0,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170433 : Forces 13 101 12 [1,2,11,8,9,7,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step170434 : Forces 13 101 12 [1,2,0,8,9,7,11,5,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step170435 : Forces 13 101 12 [1,2,0,8,9,7,0,5,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step170436 : Forces 13 101 12 [1,2,0,8,9,7,0,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104908 : Forces 13 101 11 [1,2,0,8,9,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170434⟩, True.intro⟩, step170435⟩, step170436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53936 : Forces 13 101 10 [1,2,0,8,9,7,0,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104908
  decide +kernel

theorem step170437 : Forces 13 101 12 [1,2,0,8,0,7,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170438 : Forces 13 101 12 [1,2,11,8,0,7,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step258062 : Forces 13 101 13 [1,2,0,8,11,7,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258063 : Forces 13 101 13 [1,2,12,8,11,7,9,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258064 : Forces 13 101 13 [1,2,0,8,11,7,9,5,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258065 : Forces 13 101 13 [1,2,0,8,11,7,9,5,0,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170439 : Forces 13 101 12 [1,2,0,8,11,7,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step258062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258064⟩, step258065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170440 : Forces 13 101 12 [1,2,0,8,0,7,9,5,11,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170441 : Forces 13 101 12 [1,2,0,8,0,7,9,5,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104909 : Forces 13 101 11 [1,2,0,8,0,7,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170438⟩, True.intro⟩, step170439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170440⟩, step170441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53937 : Forces 13 101 10 [1,2,0,8,0,7,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104909
  decide +kernel

theorem step170442 : Forces 13 101 12 [1,2,0,8,0,7,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170443 : Forces 13 101 12 [1,2,11,8,0,7,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258066 : Forces 13 101 13 [1,2,0,8,11,7,0,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258067 : Forces 13 101 13 [1,2,12,8,11,7,0,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258068 : Forces 13 101 13 [1,2,0,8,11,7,12,5,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258069 : Forces 13 101 13 [1,2,0,8,11,7,0,5,9,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170444 : Forces 13 101 12 [1,2,0,8,11,7,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step258066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258068⟩, True.intro⟩, True.intro⟩, step258069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258070 : Forces 13 101 13 [1,2,0,8,0,7,11,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258071 : Forces 13 101 13 [1,2,12,8,0,7,11,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258072 : Forces 13 101 13 [1,2,0,8,12,7,11,5,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258073 : Forces 13 101 13 [1,2,0,8,0,7,11,5,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170445 : Forces 13 101 12 [1,2,0,8,0,7,11,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step258070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258071⟩, True.intro⟩, step258072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170446 : Forces 13 101 12 [1,2,0,8,0,7,0,5,9,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104910 : Forces 13 101 11 [1,2,0,8,0,7,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step170442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170443⟩, True.intro⟩, step170444⟩, True.intro⟩, step170445⟩, True.intro⟩, True.intro⟩, step170446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53938 : Forces 13 101 10 [1,2,0,8,0,7,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104910
  decide +kernel

theorem step170447 : Forces 13 101 12 [1,2,0,8,0,7,0,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170448 : Forces 13 101 12 [1,2,11,8,0,7,0,5,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step170449 : Forces 13 101 12 [1,2,0,8,11,7,0,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step258074 : Forces 13 101 13 [1,2,0,8,0,7,11,5,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258075 : Forces 13 101 13 [1,2,12,8,0,7,11,5,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step258076 : Forces 13 101 13 [1,2,0,8,12,7,11,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step258077 : Forces 13 101 13 [1,2,0,8,0,7,11,5,12,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step170450 : Forces 13 101 12 [1,2,0,8,0,7,11,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step258074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258075⟩, True.intro⟩, step258076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170451 : Forces 13 101 12 [1,2,0,8,0,7,0,5,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104911 : Forces 13 101 11 [1,2,0,8,0,7,0,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step170447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170448⟩, True.intro⟩, step170449⟩, True.intro⟩, step170450⟩, True.intro⟩, step170451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53939 : Forces 13 101 10 [1,2,0,8,0,7,0,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104911
  decide +kernel

theorem step24085 : Forces 13 101 9 [1,2,0,8,0,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53935⟩, True.intro⟩, step53936⟩, True.intro⟩, step53937⟩, True.intro⟩, step53938⟩, step53939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53940 : Forces 13 101 10 [1,2,0,0,8,7,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step53941 : Forces 13 101 10 [1,2,9,0,8,7,0,5,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step170452 : Forces 13 101 12 [1,2,0,9,8,7,0,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170453 : Forces 13 101 12 [1,2,11,9,8,7,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step170454 : Forces 13 101 12 [1,2,0,9,8,7,11,5,0,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step170455 : Forces 13 101 12 [1,2,0,9,8,7,0,5,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step170456 : Forces 13 101 12 [1,2,0,9,8,7,0,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104912 : Forces 13 101 11 [1,2,0,9,8,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170454⟩, True.intro⟩, step170455⟩, step170456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53942 : Forces 13 101 10 [1,2,0,9,8,7,0,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104912
  decide +kernel

theorem step170457 : Forces 13 101 12 [1,2,0,0,8,7,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170458 : Forces 13 101 12 [1,2,11,0,8,7,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step258078 : Forces 13 101 13 [1,2,0,11,8,7,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258079 : Forces 13 101 13 [1,2,12,11,8,7,9,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258080 : Forces 13 101 13 [1,2,0,11,8,7,9,5,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step350850 : Forces 13 101 14 [1,2,0,11,8,7,9,5,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350851 : Forces 13 101 14 [1,2,13,11,8,7,9,5,0,12,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350852 : Forces 13 101 14 [1,2,0,11,8,7,9,5,13,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step258081 : Forces 13 101 13 [1,2,0,11,8,7,9,5,0,12,6,4] [] Required := by
  refine splitGap ?_ step350850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170459 : Forces 13 101 12 [1,2,0,11,8,7,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step258078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258080⟩, step258081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170460 : Forces 13 101 12 [1,2,0,0,8,7,9,5,11,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170461 : Forces 13 101 12 [1,2,0,0,8,7,9,5,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104913 : Forces 13 101 11 [1,2,0,0,8,7,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170458⟩, step170459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170460⟩, step170461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53943 : Forces 13 101 10 [1,2,0,0,8,7,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104913
  decide +kernel

theorem step170462 : Forces 13 101 12 [1,2,0,0,8,7,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170463 : Forces 13 101 12 [1,2,11,0,8,7,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258082 : Forces 13 101 13 [1,2,0,11,8,7,0,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258083 : Forces 13 101 13 [1,2,12,11,8,7,0,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258084 : Forces 13 101 13 [1,2,0,11,8,7,12,5,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258085 : Forces 13 101 13 [1,2,0,11,8,7,0,5,9,12,6,4] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step170464 : Forces 13 101 12 [1,2,0,11,8,7,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step258082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258084⟩, True.intro⟩, True.intro⟩, step258085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258086 : Forces 13 101 13 [1,2,0,0,8,7,11,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258087 : Forces 13 101 13 [1,2,12,0,8,7,11,5,9,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258088 : Forces 13 101 13 [1,2,0,12,8,7,11,5,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258089 : Forces 13 101 13 [1,2,0,0,8,7,11,5,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170465 : Forces 13 101 12 [1,2,0,0,8,7,11,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step258086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258087⟩, step258088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258090 : Forces 13 101 13 [1,2,0,0,8,7,0,5,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step258091 : Forces 13 101 13 [1,2,12,0,8,7,0,5,9,11,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258092 : Forces 13 101 13 [1,2,0,12,8,7,0,5,9,11,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step258093 : Forces 13 101 13 [1,2,0,0,8,7,12,5,9,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step170466 : Forces 13 101 12 [1,2,0,0,8,7,0,5,9,11,6,4] [] Required := by
  refine splitGap ?_ step258090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258091⟩, step258092⟩, True.intro⟩, True.intro⟩, step258093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104914 : Forces 13 101 11 [1,2,0,0,8,7,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step170462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170463⟩, step170464⟩, True.intro⟩, True.intro⟩, step170465⟩, True.intro⟩, True.intro⟩, step170466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53944 : Forces 13 101 10 [1,2,0,0,8,7,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104914
  decide +kernel

theorem step53945 : Forces 13 101 10 [1,2,0,0,8,7,0,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step24086 : Forces 13 101 9 [1,2,0,0,8,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53941⟩, step53942⟩, True.intro⟩, True.intro⟩, step53943⟩, True.intro⟩, step53944⟩, step53945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53946 : Forces 13 101 10 [1,2,0,0,0,7,8,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step53947 : Forces 13 101 10 [1,2,9,0,0,7,8,5,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xca64a5025271a58841842082102),(1,p 0x65325281a2908),(1,p 0x5d325281a2108),(1,p 0x5532528162108)] ?_
  decide +kernel

theorem step170467 : Forces 13 101 12 [1,2,0,9,0,7,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170468 : Forces 13 101 12 [1,2,11,9,0,7,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step170469 : Forces 13 101 12 [1,2,0,9,11,7,8,5,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step258094 : Forces 13 101 13 [1,2,0,9,0,7,8,5,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258095 : Forces 13 101 13 [1,2,12,9,0,7,8,5,11,0,6,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step258096 : Forces 13 101 13 [1,2,0,9,12,7,8,5,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258097 : Forces 13 101 13 [1,2,0,9,0,7,8,5,11,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170470 : Forces 13 101 12 [1,2,0,9,0,7,8,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step258094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258095⟩, True.intro⟩, step258096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258098 : Forces 13 101 13 [1,2,0,9,0,7,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258099 : Forces 13 101 13 [1,2,12,9,0,7,8,5,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step258100 : Forces 13 101 13 [1,2,0,9,12,7,8,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step258101 : Forces 13 101 13 [1,2,0,9,0,7,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170471 : Forces 13 101 12 [1,2,0,9,0,7,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step258098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258099⟩, True.intro⟩, step258100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104915 : Forces 13 101 11 [1,2,0,9,0,7,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170468⟩, True.intro⟩, step170469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170470⟩, step170471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53948 : Forces 13 101 10 [1,2,0,9,0,7,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104915
  decide +kernel

theorem step170472 : Forces 13 101 12 [1,2,0,0,9,7,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170473 : Forces 13 101 12 [1,2,11,0,9,7,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step170474 : Forces 13 101 12 [1,2,0,11,9,7,8,5,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step170475 : Forces 13 101 12 [1,2,0,0,9,7,8,5,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step258102 : Forces 13 101 13 [1,2,0,0,9,7,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step258103 : Forces 13 101 13 [1,2,12,0,9,7,8,5,0,11,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258104 : Forces 13 101 13 [1,2,0,12,9,7,8,5,0,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step258105 : Forces 13 101 13 [1,2,0,0,9,7,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step170476 : Forces 13 101 12 [1,2,0,0,9,7,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step258102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258103⟩, step258104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104916 : Forces 13 101 11 [1,2,0,0,9,7,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step170472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170473⟩, step170474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170475⟩, step170476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53949 : Forces 13 101 10 [1,2,0,0,9,7,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104916
  decide +kernel

theorem step53950 : Forces 13 101 10 [1,2,0,0,0,7,8,5,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step53951 : Forces 13 101 10 [1,2,0,0,0,7,8,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step24087 : Forces 13 101 9 [1,2,0,0,0,7,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step53946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53947⟩, step53948⟩, step53949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53950⟩, step53951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53952 : Forces 13 101 10 [1,2,0,0,0,7,0,5,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53953 : Forces 13 101 10 [1,2,9,0,0,7,0,5,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step170477 : Forces 13 101 12 [1,2,0,9,0,7,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170478 : Forces 13 101 12 [1,2,11,9,0,7,0,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258106 : Forces 13 101 13 [1,2,0,9,11,7,0,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258107 : Forces 13 101 13 [1,2,12,9,11,7,0,5,8,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step258108 : Forces 13 101 13 [1,2,0,9,11,7,12,5,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258109 : Forces 13 101 13 [1,2,0,9,11,7,0,5,8,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170479 : Forces 13 101 12 [1,2,0,9,11,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step258106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258108⟩, True.intro⟩, True.intro⟩, step258109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258110 : Forces 13 101 13 [1,2,0,9,0,7,11,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258111 : Forces 13 101 13 [1,2,12,9,0,7,11,5,8,0,6,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step258112 : Forces 13 101 13 [1,2,0,9,12,7,11,5,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258113 : Forces 13 101 13 [1,2,0,9,0,7,11,5,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170480 : Forces 13 101 12 [1,2,0,9,0,7,11,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step258110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258111⟩, True.intro⟩, step258112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170481 : Forces 13 101 12 [1,2,0,9,0,7,0,5,8,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104917 : Forces 13 101 11 [1,2,0,9,0,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170478⟩, True.intro⟩, step170479⟩, True.intro⟩, step170480⟩, True.intro⟩, True.intro⟩, step170481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53954 : Forces 13 101 10 [1,2,0,9,0,7,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104917
  decide +kernel

theorem step170482 : Forces 13 101 12 [1,2,0,0,9,7,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170483 : Forces 13 101 12 [1,2,11,0,9,7,0,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258114 : Forces 13 101 13 [1,2,0,11,9,7,0,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258115 : Forces 13 101 13 [1,2,12,11,9,7,0,5,8,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step258116 : Forces 13 101 13 [1,2,0,11,9,7,12,5,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258117 : Forces 13 101 13 [1,2,0,11,9,7,0,5,8,12,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step170484 : Forces 13 101 12 [1,2,0,11,9,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step258114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258116⟩, True.intro⟩, True.intro⟩, step258117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170485 : Forces 13 101 12 [1,2,0,0,9,7,11,5,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step170486 : Forces 13 101 12 [1,2,0,0,9,7,0,5,8,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step104918 : Forces 13 101 11 [1,2,0,0,9,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170483⟩, step170484⟩, True.intro⟩, True.intro⟩, step170485⟩, True.intro⟩, True.intro⟩, step170486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53955 : Forces 13 101 10 [1,2,0,0,9,7,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104918
  decide +kernel

theorem step170487 : Forces 13 101 12 [1,2,0,0,0,7,9,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170488 : Forces 13 101 12 [1,2,11,0,0,7,9,5,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258118 : Forces 13 101 13 [1,2,0,11,0,7,9,5,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258119 : Forces 13 101 13 [1,2,12,11,0,7,9,5,8,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258120 : Forces 13 101 13 [1,2,0,11,12,7,9,5,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step258121 : Forces 13 101 13 [1,2,0,11,0,7,9,5,8,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170489 : Forces 13 101 12 [1,2,0,11,0,7,9,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step258118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258119⟩, True.intro⟩, step258120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170490 : Forces 13 101 12 [1,2,0,0,11,7,9,5,8,0,6,4] [] Required := by
  refine priced 10002 [(556,p 0x64c5246290314714a31134618830c2),(277,p 0x19314916a40d24418820c2),(556,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170491 : Forces 13 101 12 [1,2,0,0,0,7,9,5,8,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104919 : Forces 13 101 11 [1,2,0,0,0,7,9,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step170487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170488⟩, step170489⟩, step170490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53956 : Forces 13 101 10 [1,2,0,0,0,7,9,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104919
  decide +kernel

theorem step53957 : Forces 13 101 10 [1,2,0,0,0,7,0,5,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24088 : Forces 13 101 9 [1,2,0,0,0,7,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step53952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53953⟩, step53954⟩, step53955⟩, True.intro⟩, step53956⟩, True.intro⟩, True.intro⟩, step53957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53958 : Forces 13 101 10 [1,2,0,0,0,7,0,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53959 : Forces 13 101 10 [1,2,9,0,0,7,0,5,0,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a504473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step170492 : Forces 13 101 12 [1,2,0,9,0,7,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170493 : Forces 13 101 12 [1,2,11,9,0,7,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step170494 : Forces 13 101 12 [1,2,0,9,11,7,0,5,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step170495 : Forces 13 101 12 [1,2,0,9,0,7,11,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170496 : Forces 13 101 12 [1,2,0,9,0,7,0,5,11,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104920 : Forces 13 101 11 [1,2,0,9,0,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170493⟩, True.intro⟩, step170494⟩, True.intro⟩, step170495⟩, True.intro⟩, step170496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53960 : Forces 13 101 10 [1,2,0,9,0,7,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104920
  decide +kernel

theorem step170497 : Forces 13 101 12 [1,2,0,0,9,7,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step170498 : Forces 13 101 12 [1,2,11,0,9,7,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step258122 : Forces 13 101 13 [1,2,0,11,9,7,0,5,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258123 : Forces 13 101 13 [1,2,12,11,9,7,0,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350853 : Forces 13 101 14 [1,2,0,11,9,7,12,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350854 : Forces 13 101 14 [1,2,13,11,9,7,12,5,0,8,6,4] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step350855 : Forces 13 101 14 [1,2,0,11,9,7,12,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step258124 : Forces 13 101 13 [1,2,0,11,9,7,12,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step350853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258125 : Forces 13 101 13 [1,2,0,11,9,7,0,5,12,8,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step170499 : Forces 13 101 12 [1,2,0,11,9,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step258122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258124⟩, True.intro⟩, step258125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170500 : Forces 13 101 12 [1,2,0,0,9,7,11,5,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step170501 : Forces 13 101 12 [1,2,0,0,9,7,0,5,11,8,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step104921 : Forces 13 101 11 [1,2,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step170497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170498⟩, step170499⟩, True.intro⟩, True.intro⟩, step170500⟩, True.intro⟩, step170501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53961 : Forces 13 101 10 [1,2,0,0,9,7,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104921
  decide +kernel

theorem step53962 : Forces 13 101 10 [1,2,0,0,0,7,9,5,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step53963 : Forces 13 101 10 [1,2,0,0,0,7,0,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step24089 : Forces 13 101 9 [1,2,0,0,0,7,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step53958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53959⟩, step53960⟩, step53961⟩, True.intro⟩, step53962⟩, True.intro⟩, step53963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10937 : Forces 13 101 8 [1,2,0,0,0,7,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step24083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24084⟩, step24085⟩, step24086⟩, True.intro⟩, step24087⟩, True.intro⟩, step24088⟩, step24089⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

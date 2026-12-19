import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33473 : Forces 13 101 9 [1,3,0,0,7,6,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step71974 : Forces 13 101 10 [1,3,8,0,7,6,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step71975 : Forces 13 101 10 [1,3,8,9,7,6,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step130503 : Forces 13 101 11 [1,3,8,0,7,6,9,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130504 : Forces 13 101 11 [1,3,8,10,7,6,9,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step416439 : Forces 13 101 15 [1,3,8,0,7,6,9,10,0,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step416440 : Forces 13 101 15 [1,3,8,14,7,6,9,10,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step416441 : Forces 13 101 15 [1,3,8,0,7,6,9,10,14,5,0,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step416442 : Forces 13 101 15 [1,3,8,0,7,6,9,10,0,5,14,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step373797 : Forces 13 101 14 [1,3,8,0,7,6,9,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step416439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416441⟩, True.intro⟩, step416442⟩, True.intro⟩
  decide +kernel

theorem step296534 : Forces 13 101 13 [1,3,8,0,7,6,9,10,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step373797
  decide +kernel

theorem step205515 : Forces 13 101 12 [1,3,8,0,7,6,9,10,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296534
  decide +kernel

theorem step130505 : Forces 13 101 11 [1,3,8,0,7,6,9,10,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205515
  decide +kernel

theorem step130506 : Forces 13 101 11 [1,3,8,0,7,6,9,0,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130507 : Forces 13 101 11 [1,3,8,0,7,6,9,0,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71976 : Forces 13 101 10 [1,3,8,0,7,6,9,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130505⟩, step130506⟩, True.intro⟩, step130507⟩, True.intro⟩
  decide +kernel

theorem step130508 : Forces 13 101 11 [1,3,8,0,7,6,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130509 : Forces 13 101 11 [1,3,8,10,7,6,0,9,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step416443 : Forces 13 101 15 [1,3,8,0,7,6,10,9,0,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step416444 : Forces 13 101 15 [1,3,8,14,7,6,10,9,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step416445 : Forces 13 101 15 [1,3,8,0,7,6,10,9,14,5,0,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step416446 : Forces 13 101 15 [1,3,8,0,7,6,10,9,0,5,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step373798 : Forces 13 101 14 [1,3,8,0,7,6,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step416443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416445⟩, True.intro⟩, step416446⟩, True.intro⟩
  decide +kernel

theorem step296535 : Forces 13 101 13 [1,3,8,0,7,6,10,9,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step373798
  decide +kernel

theorem step205516 : Forces 13 101 12 [1,3,8,0,7,6,10,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296535
  decide +kernel

theorem step130510 : Forces 13 101 11 [1,3,8,0,7,6,10,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205516
  decide +kernel

theorem step130511 : Forces 13 101 11 [1,3,8,0,7,6,0,9,10,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step130512 : Forces 13 101 11 [1,3,8,0,7,6,0,9,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71977 : Forces 13 101 10 [1,3,8,0,7,6,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130509⟩, True.intro⟩, True.intro⟩, step130510⟩, True.intro⟩, step130511⟩, True.intro⟩, step130512⟩, True.intro⟩
  decide +kernel

theorem step71978 : Forces 13 101 10 [1,3,8,0,7,6,0,0,9,5,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step71979 : Forces 13 101 10 [1,3,8,0,7,6,0,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33474 : Forces 13 101 9 [1,3,8,0,7,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71975⟩, True.intro⟩, True.intro⟩, step71976⟩, step71977⟩, step71978⟩, True.intro⟩, step71979⟩, True.intro⟩
  decide +kernel

theorem step71980 : Forces 13 101 10 [1,3,0,8,7,6,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step71981 : Forces 13 101 10 [1,3,9,8,7,6,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step71982 : Forces 13 101 10 [1,3,0,8,7,6,9,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step130513 : Forces 13 101 11 [1,3,0,8,7,6,0,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130514 : Forces 13 101 11 [1,3,10,8,7,6,0,9,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step205517 : Forces 13 101 12 [1,3,0,8,7,6,10,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205518 : Forces 13 101 12 [1,3,11,8,7,6,10,9,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step205519 : Forces 13 101 12 [1,3,0,8,7,6,10,9,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205520 : Forces 13 101 12 [1,3,0,8,7,6,10,9,0,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130515 : Forces 13 101 11 [1,3,0,8,7,6,10,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205519⟩, True.intro⟩, step205520⟩, True.intro⟩
  decide +kernel

theorem step130516 : Forces 13 101 11 [1,3,0,8,7,6,0,9,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130517 : Forces 13 101 11 [1,3,0,8,7,6,0,9,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71983 : Forces 13 101 10 [1,3,0,8,7,6,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130515⟩, True.intro⟩, step130516⟩, True.intro⟩, step130517⟩, True.intro⟩
  decide +kernel

theorem step130518 : Forces 13 101 11 [1,3,0,8,7,6,0,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130519 : Forces 13 101 11 [1,3,10,8,7,6,0,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205521 : Forces 13 101 12 [1,3,0,8,7,6,10,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205522 : Forces 13 101 12 [1,3,11,8,7,6,10,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205523 : Forces 13 101 12 [1,3,0,8,7,6,10,11,9,5,0,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step205524 : Forces 13 101 12 [1,3,0,8,7,6,10,0,9,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130520 : Forces 13 101 11 [1,3,0,8,7,6,10,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205523⟩, True.intro⟩, True.intro⟩, step205524⟩, True.intro⟩
  decide +kernel

theorem step205525 : Forces 13 101 12 [1,3,0,8,7,6,0,10,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step205526 : Forces 13 101 12 [1,3,11,8,7,6,0,10,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205527 : Forces 13 101 12 [1,3,0,8,7,6,11,10,9,5,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step205528 : Forces 13 101 12 [1,3,0,8,7,6,0,10,9,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130521 : Forces 13 101 11 [1,3,0,8,7,6,0,10,9,5,0,2] [] Required := by
  refine splitGap ?_ step205525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205528⟩, True.intro⟩
  decide +kernel

theorem step130522 : Forces 13 101 11 [1,3,0,8,7,6,0,0,9,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71984 : Forces 13 101 10 [1,3,0,8,7,6,0,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130520⟩, step130521⟩, True.intro⟩, True.intro⟩, step130522⟩, True.intro⟩
  decide +kernel

theorem step130523 : Forces 13 101 11 [1,3,0,8,7,6,0,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step130524 : Forces 13 101 11 [1,3,10,8,7,6,0,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130525 : Forces 13 101 11 [1,3,0,8,7,6,10,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step296536 : Forces 13 101 13 [1,3,0,8,7,6,0,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296537 : Forces 13 101 13 [1,3,12,8,7,6,0,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449726 : Forces 13 101 18 [1,3,0,8,7,6,12,10,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449727 : Forces 13 101 18 [1,3,17,8,7,6,12,10,0,5,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step449728 : Forces 13 101 18 [1,3,0,8,7,6,12,10,17,5,9,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step446178 : Forces 13 101 17 [1,3,0,8,7,6,12,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step449726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437373 : Forces 13 101 16 [1,3,0,8,7,6,12,10,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446178
  decide +kernel

theorem step416447 : Forces 13 101 15 [1,3,0,8,7,6,12,10,0,5,9,2] [] Required := by
  refine advance 3 5 ?_ step437373
  decide +kernel

theorem step373799 : Forces 13 101 14 [1,3,0,8,7,6,12,10,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416447
  decide +kernel

theorem step296538 : Forces 13 101 13 [1,3,0,8,7,6,12,10,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step373799
  decide +kernel

theorem step450622 : Forces 13 101 19 [1,3,0,8,7,6,0,10,12,5,9,2] [18] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450623 : Forces 13 101 19 [1,3,18,8,7,6,0,10,12,5,9,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step450624 : Forces 13 101 19 [1,3,0,8,7,6,18,10,12,5,9,2] [] Required := by
  refine collision 6 8 8 12 28 ?_
  decide +kernel

theorem step449729 : Forces 13 101 18 [1,3,0,8,7,6,0,10,12,5,9,2] [] Required := by
  refine splitGap ?_ step450622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446179 : Forces 13 101 17 [1,3,0,8,7,6,0,10,12,5,9,2] [] Required := by
  refine advance 8 10 ?_ step449729
  decide +kernel

theorem step437374 : Forces 13 101 16 [1,3,0,8,7,6,0,10,12,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446179
  decide +kernel

theorem step416448 : Forces 13 101 15 [1,3,0,8,7,6,0,10,12,5,9,2] [] Required := by
  refine advance 3 5 ?_ step437374
  decide +kernel

theorem step373800 : Forces 13 101 14 [1,3,0,8,7,6,0,10,12,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416448
  decide +kernel

theorem step296539 : Forces 13 101 13 [1,3,0,8,7,6,0,10,12,5,9,2] [] Required := by
  refine advance 4 6 ?_ step373800
  decide +kernel

theorem step205529 : Forces 13 101 12 [1,3,0,8,7,6,0,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296538⟩, True.intro⟩, step296539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130526 : Forces 13 101 11 [1,3,0,8,7,6,0,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205529
  decide +kernel

theorem step130527 : Forces 13 101 11 [1,3,0,8,7,6,0,0,10,5,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step71985 : Forces 13 101 10 [1,3,0,8,7,6,0,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130525⟩, step130526⟩, step130527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33475 : Forces 13 101 9 [1,3,0,8,7,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71982⟩, step71983⟩, step71984⟩, True.intro⟩, step71985⟩, True.intro⟩
  decide +kernel

theorem step71986 : Forces 13 101 10 [1,3,0,0,7,6,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step71987 : Forces 13 101 10 [1,3,9,0,7,6,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step130528 : Forces 13 101 11 [1,3,0,9,7,6,8,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130529 : Forces 13 101 11 [1,3,10,9,7,6,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step130530 : Forces 13 101 11 [1,3,0,9,7,6,8,10,0,5,0,2] [] Required := by
  refine priced 10003 [(417,p 0xc98b519312814938a4984a4a34618830c2),(1250,p 0x19316a2a4a501c318818c2),(416,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step205530 : Forces 13 101 12 [1,3,0,9,7,6,8,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205531 : Forces 13 101 12 [1,3,11,9,7,6,8,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205532 : Forces 13 101 12 [1,3,0,9,7,6,8,11,10,5,0,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step205533 : Forces 13 101 12 [1,3,0,9,7,6,8,0,10,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130531 : Forces 13 101 11 [1,3,0,9,7,6,8,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205532⟩, True.intro⟩, True.intro⟩, step205533⟩, True.intro⟩
  decide +kernel

theorem step130532 : Forces 13 101 11 [1,3,0,9,7,6,8,0,0,5,10,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step71988 : Forces 13 101 10 [1,3,0,9,7,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130530⟩, step130531⟩, True.intro⟩, step130532⟩, True.intro⟩
  decide +kernel

theorem step130533 : Forces 13 101 11 [1,3,0,0,7,6,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130534 : Forces 13 101 11 [1,3,10,0,7,6,8,9,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step130535 : Forces 13 101 11 [1,3,0,10,7,6,8,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130536 : Forces 13 101 11 [1,3,0,0,7,6,8,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130537 : Forces 13 101 11 [1,3,0,0,7,6,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71989 : Forces 13 101 10 [1,3,0,0,7,6,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130534⟩, step130535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130536⟩, True.intro⟩, step130537⟩, True.intro⟩
  decide +kernel

theorem step71990 : Forces 13 101 10 [1,3,0,0,7,6,8,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step71991 : Forces 13 101 10 [1,3,0,0,7,6,8,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33476 : Forces 13 101 9 [1,3,0,0,7,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71987⟩, step71988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71989⟩, step71990⟩, True.intro⟩, step71991⟩, True.intro⟩
  decide +kernel

theorem step71992 : Forces 13 101 10 [1,3,0,0,7,6,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71993 : Forces 13 101 10 [1,3,9,0,7,6,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step130538 : Forces 13 101 11 [1,3,0,9,7,6,0,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130539 : Forces 13 101 11 [1,3,10,9,7,6,0,8,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step130540 : Forces 13 101 11 [1,3,0,9,7,6,10,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step205534 : Forces 13 101 12 [1,3,0,9,7,6,0,8,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839439c82c518828c2),(1,p 0x64c5a862d24c839839ca24418820c2),(1,p 0x19316a2239cc1c318818c2)] ?_
  decide +kernel

theorem step205535 : Forces 13 101 12 [1,3,11,9,7,6,0,8,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205536 : Forces 13 101 12 [1,3,0,9,7,6,11,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205537 : Forces 13 101 12 [1,3,0,9,7,6,0,8,10,5,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step130541 : Forces 13 101 11 [1,3,0,9,7,6,0,8,10,5,0,2] [] Required := by
  refine splitGap ?_ step205534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205537⟩, True.intro⟩
  decide +kernel

theorem step205538 : Forces 13 101 12 [1,3,0,9,7,6,0,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step205539 : Forces 13 101 12 [1,3,11,9,7,6,0,8,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205540 : Forces 13 101 12 [1,3,0,9,7,6,11,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step205541 : Forces 13 101 12 [1,3,0,9,7,6,0,8,11,5,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130542 : Forces 13 101 11 [1,3,0,9,7,6,0,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step205538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205540⟩, True.intro⟩, step205541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71994 : Forces 13 101 10 [1,3,0,9,7,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130540⟩, True.intro⟩, step130541⟩, True.intro⟩, step130542⟩, True.intro⟩
  decide +kernel

theorem step130543 : Forces 13 101 11 [1,3,0,0,7,6,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130544 : Forces 13 101 11 [1,3,10,0,7,6,9,8,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step130545 : Forces 13 101 11 [1,3,0,10,7,6,9,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130546 : Forces 13 101 11 [1,3,0,0,7,6,9,8,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130547 : Forces 13 101 11 [1,3,0,0,7,6,9,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step71995 : Forces 13 101 10 [1,3,0,0,7,6,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130544⟩, step130545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130546⟩, True.intro⟩, step130547⟩, True.intro⟩
  decide +kernel

theorem step130548 : Forces 13 101 11 [1,3,0,0,7,6,0,8,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step130549 : Forces 13 101 11 [1,3,10,0,7,6,0,8,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step130550 : Forces 13 101 11 [1,3,0,10,7,6,0,8,9,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130551 : Forces 13 101 11 [1,3,0,0,7,6,10,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130552 : Forces 13 101 11 [1,3,0,0,7,6,0,8,9,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step71996 : Forces 13 101 10 [1,3,0,0,7,6,0,8,9,5,0,2] [] Required := by
  refine splitGap ?_ step130548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130549⟩, step130550⟩, True.intro⟩, True.intro⟩, step130551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130552⟩, True.intro⟩
  decide +kernel

theorem step130553 : Forces 13 101 11 [1,3,0,0,7,6,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step130554 : Forces 13 101 11 [1,3,10,0,7,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296540 : Forces 13 101 13 [1,3,0,10,7,6,0,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296541 : Forces 13 101 13 [1,3,12,10,7,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437375 : Forces 13 101 16 [1,3,0,10,7,6,12,8,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437376 : Forces 13 101 16 [1,3,15,10,7,6,12,8,0,5,9,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437377 : Forces 13 101 16 [1,3,0,10,7,6,12,8,15,5,9,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step416449 : Forces 13 101 15 [1,3,0,10,7,6,12,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step437375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373801 : Forces 13 101 14 [1,3,0,10,7,6,12,8,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416449
  decide +kernel

theorem step296542 : Forces 13 101 13 [1,3,0,10,7,6,12,8,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step373801
  decide +kernel

theorem step296543 : Forces 13 101 13 [1,3,0,10,7,6,0,8,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205542 : Forces 13 101 12 [1,3,0,10,7,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296542⟩, True.intro⟩, step296543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130555 : Forces 13 101 11 [1,3,0,10,7,6,0,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205542
  decide +kernel

theorem step130556 : Forces 13 101 11 [1,3,0,0,7,6,10,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130557 : Forces 13 101 11 [1,3,0,0,7,6,0,8,10,5,9,2] [] Required := by
  refine priced 3 [(1,p 0x88e730d1c318818c2)] ?_
  decide +kernel

theorem step71997 : Forces 13 101 10 [1,3,0,0,7,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130554⟩, step130555⟩, True.intro⟩, True.intro⟩, step130556⟩, True.intro⟩, step130557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33477 : Forces 13 101 9 [1,3,0,0,7,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step71992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71993⟩, step71994⟩, True.intro⟩, True.intro⟩, step71995⟩, True.intro⟩, step71996⟩, True.intro⟩, step71997⟩, True.intro⟩
  decide +kernel

theorem step33478 : Forces 13 101 9 [1,3,0,0,7,6,0,0,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step33479 : Forces 13 101 9 [1,3,0,0,7,6,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step14726 : Forces 13 101 8 [1,3,0,0,7,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33474⟩, step33475⟩, True.intro⟩, True.intro⟩, step33476⟩, step33477⟩, step33478⟩, True.intro⟩, step33479⟩, True.intro⟩
  decide +kernel

theorem step33480 : Forces 13 101 9 [1,3,0,0,0,6,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step71998 : Forces 13 101 10 [1,3,8,0,0,6,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step71999 : Forces 13 101 10 [1,3,8,9,0,6,7,0,0,5,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step130558 : Forces 13 101 11 [1,3,8,0,9,6,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130559 : Forces 13 101 11 [1,3,8,10,9,6,7,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step130560 : Forces 13 101 11 [1,3,8,0,9,6,7,10,0,5,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step130561 : Forces 13 101 11 [1,3,8,0,9,6,7,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130562 : Forces 13 101 11 [1,3,8,0,9,6,7,0,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72000 : Forces 13 101 10 [1,3,8,0,9,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130560⟩, step130561⟩, True.intro⟩, step130562⟩, True.intro⟩
  decide +kernel

theorem step72001 : Forces 13 101 10 [1,3,8,0,0,6,7,9,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step130563 : Forces 13 101 11 [1,3,8,0,0,6,7,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step130564 : Forces 13 101 11 [1,3,8,10,0,6,7,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c3c62902946)] ?_
  decide +kernel

theorem step130565 : Forces 13 101 11 [1,3,8,0,10,6,7,0,9,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step130566 : Forces 13 101 11 [1,3,8,0,0,6,7,10,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step130567 : Forces 13 101 11 [1,3,8,0,0,6,7,0,9,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72002 : Forces 13 101 10 [1,3,8,0,0,6,7,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130564⟩, step130565⟩, True.intro⟩, True.intro⟩, step130566⟩, True.intro⟩, True.intro⟩, step130567⟩, True.intro⟩
  decide +kernel

theorem step72003 : Forces 13 101 10 [1,3,8,0,0,6,7,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33481 : Forces 13 101 9 [1,3,8,0,0,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step71998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71999⟩, step72000⟩, True.intro⟩, True.intro⟩, step72001⟩, step72002⟩, True.intro⟩, step72003⟩, True.intro⟩
  decide +kernel

theorem step72004 : Forces 13 101 10 [1,3,0,8,0,6,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step72005 : Forces 13 101 10 [1,3,9,8,0,6,7,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step130568 : Forces 13 101 11 [1,3,0,8,9,6,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130569 : Forces 13 101 11 [1,3,10,8,9,6,7,0,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step130570 : Forces 13 101 11 [1,3,0,8,9,6,7,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step130571 : Forces 13 101 11 [1,3,0,8,9,6,7,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130572 : Forces 13 101 11 [1,3,0,8,9,6,7,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72006 : Forces 13 101 10 [1,3,0,8,9,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130570⟩, step130571⟩, True.intro⟩, step130572⟩, True.intro⟩
  decide +kernel

theorem step130573 : Forces 13 101 11 [1,3,0,8,0,6,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130574 : Forces 13 101 11 [1,3,10,8,0,6,7,9,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step130575 : Forces 13 101 11 [1,3,0,8,10,6,7,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130576 : Forces 13 101 11 [1,3,0,8,0,6,7,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step205543 : Forces 13 101 12 [1,3,0,8,0,6,7,9,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step205544 : Forces 13 101 12 [1,3,11,8,0,6,7,9,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205545 : Forces 13 101 12 [1,3,0,8,11,6,7,9,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step205546 : Forces 13 101 12 [1,3,0,8,0,6,7,9,11,5,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step130577 : Forces 13 101 11 [1,3,0,8,0,6,7,9,0,5,10,2] [] Required := by
  refine splitGap ?_ step205543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205544⟩, True.intro⟩, step205545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72007 : Forces 13 101 10 [1,3,0,8,0,6,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130574⟩, True.intro⟩, step130575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130576⟩, True.intro⟩, step130577⟩, True.intro⟩
  decide +kernel

theorem step72008 : Forces 13 101 10 [1,3,0,8,0,6,7,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130578 : Forces 13 101 11 [1,3,0,8,0,6,7,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step130579 : Forces 13 101 11 [1,3,10,8,0,6,7,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130580 : Forces 13 101 11 [1,3,0,8,10,6,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step296544 : Forces 13 101 13 [1,3,0,8,0,6,7,10,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296545 : Forces 13 101 13 [1,3,12,8,0,6,7,10,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437378 : Forces 13 101 16 [1,3,0,8,12,6,7,10,0,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437379 : Forces 13 101 16 [1,3,15,8,12,6,7,10,0,5,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step437380 : Forces 13 101 16 [1,3,0,8,12,6,7,10,15,5,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step416450 : Forces 13 101 15 [1,3,0,8,12,6,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step437378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373802 : Forces 13 101 14 [1,3,0,8,12,6,7,10,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416450
  decide +kernel

theorem step296546 : Forces 13 101 13 [1,3,0,8,12,6,7,10,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step373802
  decide +kernel

theorem step296547 : Forces 13 101 13 [1,3,0,8,0,6,7,10,12,5,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205547 : Forces 13 101 12 [1,3,0,8,0,6,7,10,0,5,9,2] [] Required := by
  refine splitGap ?_ step296544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296545⟩, True.intro⟩, step296546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130581 : Forces 13 101 11 [1,3,0,8,0,6,7,10,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205547
  decide +kernel

theorem step296548 : Forces 13 101 13 [1,3,0,8,0,6,7,0,10,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step296549 : Forces 13 101 13 [1,3,12,8,0,6,7,0,10,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296550 : Forces 13 101 13 [1,3,0,8,12,6,7,0,10,5,9,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step296551 : Forces 13 101 13 [1,3,0,8,0,6,7,12,10,5,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step205548 : Forces 13 101 12 [1,3,0,8,0,6,7,0,10,5,9,2] [] Required := by
  refine splitGap ?_ step296548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296549⟩, True.intro⟩, step296550⟩, True.intro⟩, True.intro⟩, step296551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130582 : Forces 13 101 11 [1,3,0,8,0,6,7,0,10,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205548
  decide +kernel

theorem step72009 : Forces 13 101 10 [1,3,0,8,0,6,7,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130579⟩, True.intro⟩, step130580⟩, True.intro⟩, True.intro⟩, step130581⟩, step130582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33482 : Forces 13 101 9 [1,3,0,8,0,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72005⟩, True.intro⟩, step72006⟩, True.intro⟩, True.intro⟩, step72007⟩, step72008⟩, True.intro⟩, step72009⟩, True.intro⟩
  decide +kernel

theorem step72010 : Forces 13 101 10 [1,3,0,0,8,6,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step72011 : Forces 13 101 10 [1,3,9,0,8,6,7,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step130583 : Forces 13 101 11 [1,3,0,9,8,6,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130584 : Forces 13 101 11 [1,3,10,9,8,6,7,0,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step130585 : Forces 13 101 11 [1,3,0,9,8,6,7,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step205549 : Forces 13 101 12 [1,3,0,9,8,6,7,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205550 : Forces 13 101 12 [1,3,11,9,8,6,7,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205551 : Forces 13 101 12 [1,3,0,9,8,6,7,11,10,5,0,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step205552 : Forces 13 101 12 [1,3,0,9,8,6,7,0,10,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130586 : Forces 13 101 11 [1,3,0,9,8,6,7,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205551⟩, True.intro⟩, True.intro⟩, step205552⟩, True.intro⟩
  decide +kernel

theorem step130587 : Forces 13 101 11 [1,3,0,9,8,6,7,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72012 : Forces 13 101 10 [1,3,0,9,8,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130585⟩, step130586⟩, True.intro⟩, step130587⟩, True.intro⟩
  decide +kernel

theorem step130588 : Forces 13 101 11 [1,3,0,0,8,6,7,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130589 : Forces 13 101 11 [1,3,10,0,8,6,7,9,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step130590 : Forces 13 101 11 [1,3,0,10,8,6,7,9,0,5,0,2] [] Required := by
  refine priced 10003 [(417,p 0xc98b519312814938a4984a4a34618830c2),(1250,p 0x19316a2a4a501c318818c2),(416,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step130591 : Forces 13 101 11 [1,3,0,0,8,6,7,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130592 : Forces 13 101 11 [1,3,0,0,8,6,7,9,0,5,10,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step72013 : Forces 13 101 10 [1,3,0,0,8,6,7,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130589⟩, step130590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130591⟩, True.intro⟩, step130592⟩, True.intro⟩
  decide +kernel

theorem step72014 : Forces 13 101 10 [1,3,0,0,8,6,7,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step72015 : Forces 13 101 10 [1,3,0,0,8,6,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33483 : Forces 13 101 9 [1,3,0,0,8,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72011⟩, step72012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72013⟩, step72014⟩, True.intro⟩, step72015⟩, True.intro⟩
  decide +kernel

theorem step72016 : Forces 13 101 10 [1,3,0,0,0,6,7,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step72017 : Forces 13 101 10 [1,3,9,0,0,6,7,8,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step130593 : Forces 13 101 11 [1,3,0,9,0,6,7,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130594 : Forces 13 101 11 [1,3,10,9,0,6,7,8,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step205553 : Forces 13 101 12 [1,3,0,9,10,6,7,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205554 : Forces 13 101 12 [1,3,11,9,10,6,7,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step205555 : Forces 13 101 12 [1,3,0,9,10,6,7,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205556 : Forces 13 101 12 [1,3,0,9,10,6,7,8,0,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130595 : Forces 13 101 11 [1,3,0,9,10,6,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205555⟩, True.intro⟩, step205556⟩, True.intro⟩
  decide +kernel

theorem step130596 : Forces 13 101 11 [1,3,0,9,0,6,7,8,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130597 : Forces 13 101 11 [1,3,0,9,0,6,7,8,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72018 : Forces 13 101 10 [1,3,0,9,0,6,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130594⟩, True.intro⟩, step130595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130596⟩, True.intro⟩, step130597⟩, True.intro⟩
  decide +kernel

theorem step72019 : Forces 13 101 10 [1,3,0,0,9,6,7,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72020 : Forces 13 101 10 [1,3,0,0,0,6,7,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step130598 : Forces 13 101 11 [1,3,0,0,0,6,7,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step130599 : Forces 13 101 11 [1,3,10,0,0,6,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296552 : Forces 13 101 13 [1,3,0,10,0,6,7,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296553 : Forces 13 101 13 [1,3,12,10,0,6,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449730 : Forces 13 101 18 [1,3,0,10,12,6,7,8,0,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449731 : Forces 13 101 18 [1,3,17,10,12,6,7,8,0,5,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step449732 : Forces 13 101 18 [1,3,0,10,12,6,7,8,17,5,9,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step446180 : Forces 13 101 17 [1,3,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step449730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437381 : Forces 13 101 16 [1,3,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446180
  decide +kernel

theorem step416451 : Forces 13 101 15 [1,3,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step437381
  decide +kernel

theorem step373803 : Forces 13 101 14 [1,3,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416451
  decide +kernel

theorem step296554 : Forces 13 101 13 [1,3,0,10,12,6,7,8,0,5,9,2] [] Required := by
  refine advance 5 7 ?_ step373803
  decide +kernel

theorem step296555 : Forces 13 101 13 [1,3,0,10,0,6,7,8,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205557 : Forces 13 101 12 [1,3,0,10,0,6,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step296552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296553⟩, True.intro⟩, step296554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130600 : Forces 13 101 11 [1,3,0,10,0,6,7,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205557
  decide +kernel

theorem step130601 : Forces 13 101 11 [1,3,0,0,10,6,7,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130602 : Forces 13 101 11 [1,3,0,0,0,6,7,8,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step72021 : Forces 13 101 10 [1,3,0,0,0,6,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step130598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130599⟩, step130600⟩, step130601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33484 : Forces 13 101 9 [1,3,0,0,0,6,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step72016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72017⟩, step72018⟩, step72019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72020⟩, True.intro⟩, step72021⟩, True.intro⟩
  decide +kernel

theorem step33485 : Forces 13 101 9 [1,3,0,0,0,6,7,0,8,5,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step33486 : Forces 13 101 9 [1,3,0,0,0,6,7,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step14727 : Forces 13 101 8 [1,3,0,0,0,6,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33481⟩, step33482⟩, step33483⟩, True.intro⟩, True.intro⟩, step33484⟩, step33485⟩, True.intro⟩, step33486⟩, True.intro⟩
  decide +kernel

end Pure13L101

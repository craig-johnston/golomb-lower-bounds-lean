import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121634 : Forces 13 101 11 [1,6,0,0,0,8,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step121635 : Forces 13 101 11 [1,6,10,0,0,8,0,4,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step282923 : Forces 13 101 13 [1,6,0,10,0,8,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365383 : Forces 13 101 14 [1,6,12,10,0,8,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step435897 : Forces 13 101 16 [1,6,12,10,13,8,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435898 : Forces 13 101 16 [1,6,12,10,13,8,15,4,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step435899 : Forces 13 101 16 [1,6,12,10,13,8,0,4,15,9,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step412345 : Forces 13 101 15 [1,6,12,10,13,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435898⟩, True.intro⟩, step435899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365384 : Forces 13 101 14 [1,6,12,10,13,8,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412345
  decide +kernel

theorem step435900 : Forces 13 101 16 [1,6,12,10,0,8,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435901 : Forces 13 101 16 [1,6,12,10,15,8,13,4,0,9,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step435902 : Forces 13 101 16 [1,6,12,10,0,8,13,4,15,9,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step412346 : Forces 13 101 15 [1,6,12,10,0,8,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365385 : Forces 13 101 14 [1,6,12,10,0,8,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412346
  decide +kernel

theorem step365386 : Forces 13 101 14 [1,6,12,10,0,8,0,4,13,9,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step282924 : Forces 13 101 13 [1,6,12,10,0,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365384⟩, True.intro⟩, step365385⟩, True.intro⟩, step365386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365387 : Forces 13 101 14 [1,6,0,10,12,8,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365388 : Forces 13 101 14 [1,6,13,10,12,8,0,4,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step435903 : Forces 13 101 16 [1,6,0,10,12,8,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435904 : Forces 13 101 16 [1,6,15,10,12,8,13,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step435905 : Forces 13 101 16 [1,6,0,10,12,8,13,4,15,9,2,3] [] Required := by
  refine collision 4 7 7 12 33 ?_
  decide +kernel

theorem step412347 : Forces 13 101 15 [1,6,0,10,12,8,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365389 : Forces 13 101 14 [1,6,0,10,12,8,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412347
  decide +kernel

theorem step365390 : Forces 13 101 14 [1,6,0,10,12,8,0,4,13,9,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step282925 : Forces 13 101 13 [1,6,0,10,12,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365389⟩, True.intro⟩, step365390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365391 : Forces 13 101 14 [1,6,0,10,0,8,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step365392 : Forces 13 101 14 [1,6,13,10,0,8,12,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step435906 : Forces 13 101 16 [1,6,0,10,13,8,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435907 : Forces 13 101 16 [1,6,15,10,13,8,12,4,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step435908 : Forces 13 101 16 [1,6,0,10,13,8,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step412348 : Forces 13 101 15 [1,6,0,10,13,8,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365393 : Forces 13 101 14 [1,6,0,10,13,8,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412348
  decide +kernel

theorem step365394 : Forces 13 101 14 [1,6,0,10,0,8,12,4,13,9,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step282926 : Forces 13 101 13 [1,6,0,10,0,8,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365392⟩, True.intro⟩, step365393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282927 : Forces 13 101 13 [1,6,0,10,0,8,0,4,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step194127 : Forces 13 101 12 [1,6,0,10,0,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step282923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282924⟩, True.intro⟩, step282925⟩, True.intro⟩, step282926⟩, True.intro⟩, step282927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121636 : Forces 13 101 11 [1,6,0,10,0,8,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194127
  decide +kernel

theorem step282928 : Forces 13 101 13 [1,6,0,0,10,8,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step282929 : Forces 13 101 13 [1,6,12,0,10,8,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step365395 : Forces 13 101 14 [1,6,0,12,10,8,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435909 : Forces 13 101 16 [1,6,13,12,10,8,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435910 : Forces 13 101 16 [1,6,13,12,10,8,15,4,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step435911 : Forces 13 101 16 [1,6,13,12,10,8,0,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step412349 : Forces 13 101 15 [1,6,13,12,10,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435910⟩, True.intro⟩, step435911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365396 : Forces 13 101 14 [1,6,13,12,10,8,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412349
  decide +kernel

theorem step435912 : Forces 13 101 16 [1,6,0,12,10,8,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435913 : Forces 13 101 16 [1,6,15,12,10,8,13,4,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step435914 : Forces 13 101 16 [1,6,0,12,10,8,13,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step412350 : Forces 13 101 15 [1,6,0,12,10,8,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365397 : Forces 13 101 14 [1,6,0,12,10,8,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412350
  decide +kernel

theorem step365398 : Forces 13 101 14 [1,6,0,12,10,8,0,4,13,9,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step282930 : Forces 13 101 13 [1,6,0,12,10,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365397⟩, True.intro⟩, step365398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365399 : Forces 13 101 14 [1,6,0,0,10,8,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step365400 : Forces 13 101 14 [1,6,13,0,10,8,12,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step435915 : Forces 13 101 16 [1,6,0,13,10,8,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435916 : Forces 13 101 16 [1,6,15,13,10,8,12,4,0,9,2,3] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step435917 : Forces 13 101 16 [1,6,0,13,10,8,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step412351 : Forces 13 101 15 [1,6,0,13,10,8,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365401 : Forces 13 101 14 [1,6,0,13,10,8,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412351
  decide +kernel

theorem step365402 : Forces 13 101 14 [1,6,0,0,10,8,12,4,13,9,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step282931 : Forces 13 101 13 [1,6,0,0,10,8,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365400⟩, step365401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282932 : Forces 13 101 13 [1,6,0,0,10,8,0,4,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step194128 : Forces 13 101 12 [1,6,0,0,10,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step282928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282929⟩, step282930⟩, True.intro⟩, True.intro⟩, step282931⟩, True.intro⟩, step282932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121637 : Forces 13 101 11 [1,6,0,0,10,8,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step194128
  decide +kernel

theorem step121638 : Forces 13 101 11 [1,6,0,0,0,8,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121639 : Forces 13 101 11 [1,6,0,0,0,8,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66376 : Forces 13 101 10 [1,6,0,0,0,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121635⟩, step121636⟩, step121637⟩, True.intro⟩, step121638⟩, True.intro⟩, step121639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70973 : Forces 13 101 10 [1,3,0,0,0,0,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step70974 : Forces 13 101 10 [1,3,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step128910 : Forces 13 101 11 [1,3,0,9,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step128911 : Forces 13 101 11 [1,3,10,9,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203545 : Forces 13 101 12 [1,3,0,9,10,0,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step203546 : Forces 13 101 12 [1,3,11,9,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294254 : Forces 13 101 13 [1,3,0,9,10,11,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294255 : Forces 13 101 13 [1,3,12,9,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415828 : Forces 13 101 15 [1,3,0,9,10,11,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415829 : Forces 13 101 15 [1,3,14,9,10,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415830 : Forces 13 101 15 [1,3,0,9,10,11,12,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step372593 : Forces 13 101 14 [1,3,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294256 : Forces 13 101 13 [1,3,0,9,10,11,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372593
  decide +kernel

theorem step294257 : Forces 13 101 13 [1,3,0,9,10,11,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step203547 : Forces 13 101 12 [1,3,0,9,10,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294256⟩, True.intro⟩, step294257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294258 : Forces 13 101 13 [1,3,0,9,10,0,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step294259 : Forces 13 101 13 [1,3,12,9,10,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415831 : Forces 13 101 15 [1,3,0,9,10,12,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415832 : Forces 13 101 15 [1,3,14,9,10,12,11,5,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step415833 : Forces 13 101 15 [1,3,0,9,10,12,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step372594 : Forces 13 101 14 [1,3,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294260 : Forces 13 101 13 [1,3,0,9,10,12,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372594
  decide +kernel

theorem step294261 : Forces 13 101 13 [1,3,0,9,10,0,11,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step203548 : Forces 13 101 12 [1,3,0,9,10,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294259⟩, True.intro⟩, True.intro⟩, step294260⟩, True.intro⟩, True.intro⟩, step294261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203549 : Forces 13 101 12 [1,3,0,9,10,0,0,5,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step128912 : Forces 13 101 11 [1,3,0,9,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203546⟩, True.intro⟩, True.intro⟩, step203547⟩, step203548⟩, True.intro⟩, step203549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203550 : Forces 13 101 12 [1,3,0,9,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203551 : Forces 13 101 12 [1,3,11,9,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294262 : Forces 13 101 13 [1,3,0,9,11,10,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294263 : Forces 13 101 13 [1,3,12,9,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415834 : Forces 13 101 15 [1,3,0,9,11,10,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415835 : Forces 13 101 15 [1,3,14,9,11,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415836 : Forces 13 101 15 [1,3,0,9,11,10,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step372595 : Forces 13 101 14 [1,3,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294264 : Forces 13 101 13 [1,3,0,9,11,10,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372595
  decide +kernel

theorem step294265 : Forces 13 101 13 [1,3,0,9,11,10,0,5,12,7,6,2] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step203552 : Forces 13 101 12 [1,3,0,9,11,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294264⟩, True.intro⟩, step294265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294266 : Forces 13 101 13 [1,3,0,9,0,10,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step294267 : Forces 13 101 13 [1,3,12,9,0,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step294268 : Forces 13 101 13 [1,3,0,9,12,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step294269 : Forces 13 101 13 [1,3,0,9,0,10,11,5,12,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step203553 : Forces 13 101 12 [1,3,0,9,0,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294267⟩, True.intro⟩, step294268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203554 : Forces 13 101 12 [1,3,0,9,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step128913 : Forces 13 101 11 [1,3,0,9,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203551⟩, True.intro⟩, step203552⟩, True.intro⟩, step203553⟩, True.intro⟩, step203554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128914 : Forces 13 101 11 [1,3,0,9,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step128915 : Forces 13 101 11 [1,3,0,9,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70975 : Forces 13 101 10 [1,3,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128911⟩, True.intro⟩, step128912⟩, step128913⟩, step128914⟩, True.intro⟩, step128915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128916 : Forces 13 101 11 [1,3,0,0,9,0,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step128917 : Forces 13 101 11 [1,3,10,0,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203555 : Forces 13 101 12 [1,3,0,10,9,0,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step203556 : Forces 13 101 12 [1,3,11,10,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294270 : Forces 13 101 13 [1,3,0,10,9,11,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294271 : Forces 13 101 13 [1,3,12,10,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415837 : Forces 13 101 15 [1,3,0,10,9,11,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415838 : Forces 13 101 15 [1,3,14,10,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415839 : Forces 13 101 15 [1,3,0,10,9,11,12,5,14,7,6,2] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step372596 : Forces 13 101 14 [1,3,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294272 : Forces 13 101 13 [1,3,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372596
  decide +kernel

theorem step294273 : Forces 13 101 13 [1,3,0,10,9,11,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step203557 : Forces 13 101 12 [1,3,0,10,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294272⟩, True.intro⟩, step294273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294274 : Forces 13 101 13 [1,3,0,10,9,0,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step294275 : Forces 13 101 13 [1,3,12,10,9,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415840 : Forces 13 101 15 [1,3,0,10,9,12,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415841 : Forces 13 101 15 [1,3,14,10,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step415842 : Forces 13 101 15 [1,3,0,10,9,12,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step372597 : Forces 13 101 14 [1,3,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294276 : Forces 13 101 13 [1,3,0,10,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372597
  decide +kernel

theorem step294277 : Forces 13 101 13 [1,3,0,10,9,0,11,5,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step203558 : Forces 13 101 12 [1,3,0,10,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294275⟩, True.intro⟩, True.intro⟩, step294276⟩, True.intro⟩, True.intro⟩, step294277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203559 : Forces 13 101 12 [1,3,0,10,9,0,0,5,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step128918 : Forces 13 101 11 [1,3,0,10,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203556⟩, True.intro⟩, True.intro⟩, step203557⟩, step203558⟩, True.intro⟩, step203559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203560 : Forces 13 101 12 [1,3,0,0,9,10,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step203561 : Forces 13 101 12 [1,3,11,0,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294278 : Forces 13 101 13 [1,3,0,11,9,10,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294279 : Forces 13 101 13 [1,3,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415843 : Forces 13 101 15 [1,3,0,11,9,10,12,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415844 : Forces 13 101 15 [1,3,14,11,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415845 : Forces 13 101 15 [1,3,0,11,9,10,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step372598 : Forces 13 101 14 [1,3,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294280 : Forces 13 101 13 [1,3,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372598
  decide +kernel

theorem step294281 : Forces 13 101 13 [1,3,0,11,9,10,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step203562 : Forces 13 101 12 [1,3,0,11,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294280⟩, True.intro⟩, step294281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294282 : Forces 13 101 13 [1,3,0,0,9,10,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step294283 : Forces 13 101 13 [1,3,12,0,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step294284 : Forces 13 101 13 [1,3,0,12,9,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step294285 : Forces 13 101 13 [1,3,0,0,9,10,11,5,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step203563 : Forces 13 101 12 [1,3,0,0,9,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294283⟩, step294284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203564 : Forces 13 101 12 [1,3,0,0,9,10,0,5,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step128919 : Forces 13 101 11 [1,3,0,0,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203561⟩, step203562⟩, True.intro⟩, True.intro⟩, step203563⟩, True.intro⟩, step203564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128920 : Forces 13 101 11 [1,3,0,0,9,0,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step128921 : Forces 13 101 11 [1,3,0,0,9,0,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70976 : Forces 13 101 10 [1,3,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128917⟩, step128918⟩, True.intro⟩, step128919⟩, step128920⟩, True.intro⟩, step128921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128922 : Forces 13 101 11 [1,3,0,0,0,9,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128923 : Forces 13 101 11 [1,3,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203565 : Forces 13 101 12 [1,3,0,10,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203566 : Forces 13 101 12 [1,3,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294286 : Forces 13 101 13 [1,3,0,10,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294287 : Forces 13 101 13 [1,3,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step294288 : Forces 13 101 13 [1,3,0,10,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step294289 : Forces 13 101 13 [1,3,0,10,11,9,0,5,12,7,6,2] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step203567 : Forces 13 101 12 [1,3,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294288⟩, True.intro⟩, step294289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294290 : Forces 13 101 13 [1,3,0,10,0,9,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step294291 : Forces 13 101 13 [1,3,12,10,0,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415846 : Forces 13 101 15 [1,3,0,10,12,9,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450915 : Forces 13 101 20 [1,3,14,10,12,9,11,5,0,7,6,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450916 : Forces 13 101 20 [1,3,14,10,12,9,11,5,19,7,6,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step450615 : Forces 13 101 19 [1,3,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step450915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449688 : Forces 13 101 18 [1,3,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 0 3 ?_ step450615
  decide +kernel

theorem step446111 : Forces 13 101 17 [1,3,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 1 3 ?_ step449688
  decide +kernel

theorem step437028 : Forces 13 101 16 [1,3,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step446111
  decide +kernel

theorem step415847 : Forces 13 101 15 [1,3,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step437028
  decide +kernel

theorem step415848 : Forces 13 101 15 [1,3,0,10,12,9,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step372599 : Forces 13 101 14 [1,3,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294292 : Forces 13 101 13 [1,3,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372599
  decide +kernel

theorem step294293 : Forces 13 101 13 [1,3,0,10,0,9,11,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step203568 : Forces 13 101 12 [1,3,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294291⟩, True.intro⟩, step294292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203569 : Forces 13 101 12 [1,3,0,10,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128924 : Forces 13 101 11 [1,3,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203566⟩, True.intro⟩, step203567⟩, True.intro⟩, step203568⟩, True.intro⟩, step203569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203570 : Forces 13 101 12 [1,3,0,0,10,9,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step203571 : Forces 13 101 12 [1,3,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294294 : Forces 13 101 13 [1,3,0,11,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294295 : Forces 13 101 13 [1,3,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step294296 : Forces 13 101 13 [1,3,0,11,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step294297 : Forces 13 101 13 [1,3,0,11,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step203572 : Forces 13 101 12 [1,3,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294296⟩, True.intro⟩, step294297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294298 : Forces 13 101 13 [1,3,0,0,10,9,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step294299 : Forces 13 101 13 [1,3,12,0,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415849 : Forces 13 101 15 [1,3,0,12,10,9,11,5,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415850 : Forces 13 101 15 [1,3,14,12,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step415851 : Forces 13 101 15 [1,3,0,12,10,9,11,5,14,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step372600 : Forces 13 101 14 [1,3,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step415849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294300 : Forces 13 101 13 [1,3,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372600
  decide +kernel

theorem step294301 : Forces 13 101 13 [1,3,0,0,10,9,11,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step203573 : Forces 13 101 12 [1,3,0,0,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294299⟩, step294300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203574 : Forces 13 101 12 [1,3,0,0,10,9,0,5,11,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step128925 : Forces 13 101 11 [1,3,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203571⟩, step203572⟩, True.intro⟩, True.intro⟩, step203573⟩, True.intro⟩, step203574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128926 : Forces 13 101 11 [1,3,0,0,0,9,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step128927 : Forces 13 101 11 [1,3,0,0,0,9,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70977 : Forces 13 101 10 [1,3,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128923⟩, step128924⟩, step128925⟩, True.intro⟩, step128926⟩, True.intro⟩, step128927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128928 : Forces 13 101 11 [1,3,0,0,0,0,9,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step128929 : Forces 13 101 11 [1,3,10,0,0,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203575 : Forces 13 101 12 [1,3,0,10,0,0,9,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step203576 : Forces 13 101 12 [1,3,11,10,0,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294302 : Forces 13 101 13 [1,3,0,10,11,0,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step294303 : Forces 13 101 13 [1,3,12,10,11,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step294304 : Forces 13 101 13 [1,3,0,10,11,12,9,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step294305 : Forces 13 101 13 [1,3,0,10,11,0,9,5,12,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step203577 : Forces 13 101 12 [1,3,0,10,11,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294303⟩, True.intro⟩, True.intro⟩, step294304⟩, True.intro⟩, True.intro⟩, step294305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294306 : Forces 13 101 13 [1,3,0,10,0,11,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step294307 : Forces 13 101 13 [1,3,12,10,0,11,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446112 : Forces 13 101 17 [1,3,0,10,12,11,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446113 : Forces 13 101 17 [1,3,16,10,12,11,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step446114 : Forces 13 101 17 [1,3,0,10,12,11,9,5,16,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step437029 : Forces 13 101 16 [1,3,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step446112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415852 : Forces 13 101 15 [1,3,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step437029
  decide +kernel

theorem step372601 : Forces 13 101 14 [1,3,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step415852
  decide +kernel

theorem step294308 : Forces 13 101 13 [1,3,0,10,12,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372601
  decide +kernel

theorem step294309 : Forces 13 101 13 [1,3,0,10,0,11,9,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step203578 : Forces 13 101 12 [1,3,0,10,0,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294307⟩, True.intro⟩, step294308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203579 : Forces 13 101 12 [1,3,0,10,0,0,9,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step128930 : Forces 13 101 11 [1,3,0,10,0,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203576⟩, True.intro⟩, step203577⟩, step203578⟩, True.intro⟩, True.intro⟩, step203579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203580 : Forces 13 101 12 [1,3,0,0,10,0,9,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step203581 : Forces 13 101 12 [1,3,11,0,10,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294310 : Forces 13 101 13 [1,3,0,11,10,0,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step294311 : Forces 13 101 13 [1,3,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step294312 : Forces 13 101 13 [1,3,0,11,10,12,9,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step294313 : Forces 13 101 13 [1,3,0,11,10,0,9,5,12,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step203582 : Forces 13 101 12 [1,3,0,11,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294311⟩, True.intro⟩, True.intro⟩, step294312⟩, True.intro⟩, True.intro⟩, step294313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294314 : Forces 13 101 13 [1,3,0,0,10,11,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step294315 : Forces 13 101 13 [1,3,12,0,10,11,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446115 : Forces 13 101 17 [1,3,0,12,10,11,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446116 : Forces 13 101 17 [1,3,16,12,10,11,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step446117 : Forces 13 101 17 [1,3,0,12,10,11,9,5,16,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step437030 : Forces 13 101 16 [1,3,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step446115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415853 : Forces 13 101 15 [1,3,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step437030
  decide +kernel

theorem step372602 : Forces 13 101 14 [1,3,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step415853
  decide +kernel

theorem step294316 : Forces 13 101 13 [1,3,0,12,10,11,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372602
  decide +kernel

theorem step294317 : Forces 13 101 13 [1,3,0,0,10,11,9,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step203583 : Forces 13 101 12 [1,3,0,0,10,11,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294315⟩, step294316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203584 : Forces 13 101 12 [1,3,0,0,10,0,9,5,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128931 : Forces 13 101 11 [1,3,0,0,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203581⟩, step203582⟩, True.intro⟩, step203583⟩, True.intro⟩, True.intro⟩, step203584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203585 : Forces 13 101 12 [1,3,0,0,0,10,9,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step203586 : Forces 13 101 12 [1,3,11,0,0,10,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step294318 : Forces 13 101 13 [1,3,0,11,0,10,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step294319 : Forces 13 101 13 [1,3,12,11,0,10,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446118 : Forces 13 101 17 [1,3,0,11,12,10,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446119 : Forces 13 101 17 [1,3,16,11,12,10,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step446120 : Forces 13 101 17 [1,3,0,11,12,10,9,5,16,7,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step437031 : Forces 13 101 16 [1,3,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step446118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415854 : Forces 13 101 15 [1,3,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step437031
  decide +kernel

theorem step372603 : Forces 13 101 14 [1,3,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step415854
  decide +kernel

theorem step294320 : Forces 13 101 13 [1,3,0,11,12,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372603
  decide +kernel

theorem step294321 : Forces 13 101 13 [1,3,0,11,0,10,9,5,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step203587 : Forces 13 101 12 [1,3,0,11,0,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294319⟩, True.intro⟩, step294320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294322 : Forces 13 101 13 [1,3,0,0,11,10,9,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step294323 : Forces 13 101 13 [1,3,12,0,11,10,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446121 : Forces 13 101 17 [1,3,0,12,11,10,9,5,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446122 : Forces 13 101 17 [1,3,16,12,11,10,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step446123 : Forces 13 101 17 [1,3,0,12,11,10,9,5,16,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step437032 : Forces 13 101 16 [1,3,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step446121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415855 : Forces 13 101 15 [1,3,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step437032
  decide +kernel

theorem step372604 : Forces 13 101 14 [1,3,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step415855
  decide +kernel

theorem step294324 : Forces 13 101 13 [1,3,0,12,11,10,9,5,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step372604
  decide +kernel

theorem step294325 : Forces 13 101 13 [1,3,0,0,11,10,9,5,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step203588 : Forces 13 101 12 [1,3,0,0,11,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step294322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294323⟩, step294324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203589 : Forces 13 101 12 [1,3,0,0,0,10,9,5,11,7,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step128932 : Forces 13 101 11 [1,3,0,0,0,10,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step203585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203586⟩, step203587⟩, step203588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128933 : Forces 13 101 11 [1,3,0,0,0,0,9,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70978 : Forces 13 101 10 [1,3,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128929⟩, step128930⟩, step128931⟩, step128932⟩, True.intro⟩, True.intro⟩, step128933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70979 : Forces 13 101 10 [1,3,0,0,0,0,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step33061 : Forces 13 101 9 [1,3,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step70973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70974⟩, step70975⟩, step70976⟩, step70977⟩, step70978⟩, True.intro⟩, step70979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14634 : Forces 13 101 8 [1,3,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step33061
  decide +kernel

theorem step6822 : Forces 13 101 7 [1,3,0,0,0,0,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

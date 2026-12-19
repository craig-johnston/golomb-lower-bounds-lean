import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16697 : Forces 13 101 8 [1,0,0,0,0,3,0,4,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step16698 : Forces 13 101 8 [1,7,0,0,0,3,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step78461 : Forces 13 101 10 [1,0,7,0,0,3,0,4,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step308700 : Forces 13 101 13 [1,9,7,0,0,3,0,4,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step420303 : Forces 13 101 15 [1,9,7,12,0,3,0,4,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420304 : Forces 13 101 15 [1,9,7,12,14,3,0,4,0,5,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step420305 : Forces 13 101 15 [1,9,7,12,0,3,14,4,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step420306 : Forces 13 101 15 [1,9,7,12,0,3,0,4,14,5,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step380787 : Forces 13 101 14 [1,9,7,12,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step420303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420304⟩, True.intro⟩, step420305⟩, True.intro⟩, step420306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308701 : Forces 13 101 13 [1,9,7,12,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380787
  decide +kernel

theorem step420307 : Forces 13 101 15 [1,9,7,0,12,3,0,4,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450700 : Forces 13 101 19 [1,9,7,14,12,3,0,4,0,5,6,2] [18] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450701 : Forces 13 101 19 [1,9,7,14,12,3,18,4,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step450702 : Forces 13 101 19 [1,9,7,14,12,3,0,4,18,5,6,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step449990 : Forces 13 101 18 [1,9,7,14,12,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step450700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450701⟩, True.intro⟩, step450702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447168 : Forces 13 101 17 [1,9,7,14,12,3,0,4,0,5,6,2] [] Required := by
  refine advance 0 3 ?_ step449990
  decide +kernel

theorem step439388 : Forces 13 101 16 [1,9,7,14,12,3,0,4,0,5,6,2] [] Required := by
  refine advance 1 3 ?_ step447168
  decide +kernel

theorem step420308 : Forces 13 101 15 [1,9,7,14,12,3,0,4,0,5,6,2] [] Required := by
  refine advance 4 6 ?_ step439388
  decide +kernel

theorem step420309 : Forces 13 101 15 [1,9,7,0,12,3,14,4,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step420310 : Forces 13 101 15 [1,9,7,0,12,3,0,4,14,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x111ce6122106),(1,p 0x1ce7122106)] ?_
  decide +kernel

theorem step380788 : Forces 13 101 14 [1,9,7,0,12,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step420307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420308⟩, True.intro⟩, True.intro⟩, step420309⟩, True.intro⟩, step420310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308702 : Forces 13 101 13 [1,9,7,0,12,3,0,4,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380788
  decide +kernel

theorem step308703 : Forces 13 101 13 [1,9,7,0,0,3,12,4,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step308704 : Forces 13 101 13 [1,9,7,0,0,3,0,4,12,5,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step215890 : Forces 13 101 12 [1,9,7,0,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step308700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308701⟩, step308702⟩, True.intro⟩, step308703⟩, True.intro⟩, step308704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138789 : Forces 13 101 11 [1,9,7,0,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step215890
  decide +kernel

theorem step78462 : Forces 13 101 10 [1,9,7,0,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step138789
  decide +kernel

theorem step138790 : Forces 13 101 11 [1,0,7,9,0,3,0,4,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step138791 : Forces 13 101 11 [1,10,7,9,0,3,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138792 : Forces 13 101 11 [1,0,7,9,10,3,0,4,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step138793 : Forces 13 101 11 [1,0,7,9,0,3,10,4,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138794 : Forces 13 101 11 [1,0,7,9,0,3,0,4,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step78463 : Forces 13 101 10 [1,0,7,9,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step138790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138791⟩, True.intro⟩, True.intro⟩, step138792⟩, True.intro⟩, step138793⟩, True.intro⟩, step138794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138795 : Forces 13 101 11 [1,0,7,0,9,3,0,4,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138796 : Forces 13 101 11 [1,10,7,0,9,3,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138797 : Forces 13 101 11 [1,0,7,10,9,3,0,4,0,5,6,2] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step138798 : Forces 13 101 11 [1,0,7,0,9,3,10,4,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138799 : Forces 13 101 11 [1,0,7,0,9,3,0,4,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step78464 : Forces 13 101 10 [1,0,7,0,9,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step138795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138796⟩, True.intro⟩, step138797⟩, True.intro⟩, True.intro⟩, step138798⟩, True.intro⟩, step138799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78465 : Forces 13 101 10 [1,0,7,0,0,3,9,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step78466 : Forces 13 101 10 [1,0,7,0,0,3,0,4,9,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step37218 : Forces 13 101 9 [1,0,7,0,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step78461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78462⟩, True.intro⟩, step78463⟩, step78464⟩, True.intro⟩, step78465⟩, True.intro⟩, step78466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16699 : Forces 13 101 8 [1,0,7,0,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step37218
  decide +kernel

theorem step78467 : Forces 13 101 10 [1,0,0,7,0,3,0,4,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step308705 : Forces 13 101 13 [1,9,0,7,0,3,0,4,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step420311 : Forces 13 101 15 [1,9,12,7,0,3,0,4,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420312 : Forces 13 101 15 [1,9,12,7,14,3,0,4,0,5,6,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step420313 : Forces 13 101 15 [1,9,12,7,0,3,14,4,0,5,6,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step420314 : Forces 13 101 15 [1,9,12,7,0,3,0,4,14,5,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step380789 : Forces 13 101 14 [1,9,12,7,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step420311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420312⟩, True.intro⟩, step420313⟩, True.intro⟩, step420314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308706 : Forces 13 101 13 [1,9,12,7,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380789
  decide +kernel

theorem step420315 : Forces 13 101 15 [1,9,0,7,12,3,0,4,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447169 : Forces 13 101 17 [1,9,14,7,12,3,0,4,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447170 : Forces 13 101 17 [1,9,14,7,12,3,16,4,0,5,6,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447171 : Forces 13 101 17 [1,9,14,7,12,3,0,4,16,5,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step439389 : Forces 13 101 16 [1,9,14,7,12,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step447169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447170⟩, True.intro⟩, step447171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420316 : Forces 13 101 15 [1,9,14,7,12,3,0,4,0,5,6,2] [] Required := by
  refine advance 4 6 ?_ step439389
  decide +kernel

theorem step447172 : Forces 13 101 17 [1,9,0,7,12,3,14,4,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447173 : Forces 13 101 17 [1,9,16,7,12,3,14,4,0,5,6,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step447174 : Forces 13 101 17 [1,9,0,7,12,3,14,4,16,5,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439390 : Forces 13 101 16 [1,9,0,7,12,3,14,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step447172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420317 : Forces 13 101 15 [1,9,0,7,12,3,14,4,0,5,6,2] [] Required := by
  refine advance 4 6 ?_ step439390
  decide +kernel

theorem step420318 : Forces 13 101 15 [1,9,0,7,12,3,0,4,14,5,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step380790 : Forces 13 101 14 [1,9,0,7,12,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step420315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420317⟩, True.intro⟩, step420318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308707 : Forces 13 101 13 [1,9,0,7,12,3,0,4,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380790
  decide +kernel

theorem step420319 : Forces 13 101 15 [1,9,0,7,0,3,12,4,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449991 : Forces 13 101 18 [1,9,14,7,0,3,12,4,0,5,6,2] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449992 : Forces 13 101 18 [1,9,14,7,17,3,12,4,0,5,6,2] [] Required := by
  refine collision 0 3 3 5 24 ?_
  decide +kernel

theorem step449993 : Forces 13 101 18 [1,9,14,7,0,3,12,4,17,5,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step447175 : Forces 13 101 17 [1,9,14,7,0,3,12,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step449991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439391 : Forces 13 101 16 [1,9,14,7,0,3,12,4,0,5,6,2] [] Required := by
  refine advance 6 8 ?_ step447175
  decide +kernel

theorem step420320 : Forces 13 101 15 [1,9,14,7,0,3,12,4,0,5,6,2] [] Required := by
  refine advance 5 7 ?_ step439391
  decide +kernel

theorem step420321 : Forces 13 101 15 [1,9,0,7,14,3,12,4,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c2c418820c2),(4,p 0x18c6)] ?_
  decide +kernel

theorem step420322 : Forces 13 101 15 [1,9,0,7,0,3,12,4,14,5,6,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step380791 : Forces 13 101 14 [1,9,0,7,0,3,12,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step420319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420320⟩, True.intro⟩, step420321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308708 : Forces 13 101 13 [1,9,0,7,0,3,12,4,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380791
  decide +kernel

theorem step308709 : Forces 13 101 13 [1,9,0,7,0,3,0,4,12,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215891 : Forces 13 101 12 [1,9,0,7,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step308705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308706⟩, True.intro⟩, step308707⟩, True.intro⟩, step308708⟩, True.intro⟩, step308709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138800 : Forces 13 101 11 [1,9,0,7,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step215891
  decide +kernel

theorem step78468 : Forces 13 101 10 [1,9,0,7,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step138800
  decide +kernel

theorem step138801 : Forces 13 101 11 [1,0,9,7,0,3,0,4,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step138802 : Forces 13 101 11 [1,10,9,7,0,3,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138803 : Forces 13 101 11 [1,0,9,7,10,3,0,4,0,5,6,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step138804 : Forces 13 101 11 [1,0,9,7,0,3,10,4,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138805 : Forces 13 101 11 [1,0,9,7,0,3,0,4,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step78469 : Forces 13 101 10 [1,0,9,7,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step138801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138802⟩, True.intro⟩, True.intro⟩, step138803⟩, True.intro⟩, step138804⟩, True.intro⟩, step138805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78470 : Forces 13 101 10 [1,0,0,7,9,3,0,4,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98941524e61072883906962082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step78471 : Forces 13 101 10 [1,0,0,7,0,3,9,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step78472 : Forces 13 101 10 [1,0,0,7,0,3,0,4,9,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step37219 : Forces 13 101 9 [1,0,0,7,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step78467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78468⟩, step78469⟩, True.intro⟩, step78470⟩, True.intro⟩, step78471⟩, True.intro⟩, step78472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16700 : Forces 13 101 8 [1,0,0,7,0,3,0,4,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step37219
  decide +kernel

theorem step16701 : Forces 13 101 8 [1,0,0,0,7,3,0,4,0,5,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1931282241cc20e51a6922082),(1111,p 0x1729282241cc20e51a48e1882),(1111,p 0x1238a1082)] ?_
  decide +kernel

theorem step16702 : Forces 13 101 8 [1,0,0,0,0,3,7,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step16703 : Forces 13 101 8 [1,0,0,0,0,3,0,4,7,5,6,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step7702 : Forces 13 101 7 [1,0,0,0,0,3,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step16697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16698⟩, step16699⟩, step16700⟩, step16701⟩, True.intro⟩, step16702⟩, True.intro⟩, step16703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7703 : Forces 13 101 7 [1,0,0,0,0,3,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step7704 : Forces 13 101 7 [1,6,0,0,0,3,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step37220 : Forces 13 101 9 [1,0,6,0,0,3,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step138806 : Forces 13 101 11 [1,8,6,0,0,3,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step215892 : Forces 13 101 12 [1,8,6,10,0,3,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215893 : Forces 13 101 12 [1,8,6,10,11,3,0,4,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step215894 : Forces 13 101 12 [1,8,6,10,0,3,11,4,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step215895 : Forces 13 101 12 [1,8,6,10,0,3,0,4,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step215896 : Forces 13 101 12 [1,8,6,10,0,3,0,4,0,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step138807 : Forces 13 101 11 [1,8,6,10,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step215892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215893⟩, True.intro⟩, step215894⟩, True.intro⟩, step215895⟩, step215896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215897 : Forces 13 101 12 [1,8,6,0,10,3,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step215898 : Forces 13 101 12 [1,8,6,11,10,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step215899 : Forces 13 101 12 [1,8,6,0,10,3,11,4,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step215900 : Forces 13 101 12 [1,8,6,0,10,3,0,4,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step308710 : Forces 13 101 13 [1,8,6,0,10,3,0,4,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step308711 : Forces 13 101 13 [1,8,6,12,10,3,0,4,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step308712 : Forces 13 101 13 [1,8,6,0,10,3,12,4,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step308713 : Forces 13 101 13 [1,8,6,0,10,3,0,4,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step215901 : Forces 13 101 12 [1,8,6,0,10,3,0,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step308710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308711⟩, True.intro⟩, True.intro⟩, step308712⟩, True.intro⟩, step308713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138808 : Forces 13 101 11 [1,8,6,0,10,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step215897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215898⟩, True.intro⟩, True.intro⟩, step215899⟩, True.intro⟩, step215900⟩, step215901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138809 : Forces 13 101 11 [1,8,6,0,0,3,10,4,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step138810 : Forces 13 101 11 [1,8,6,0,0,3,0,4,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step138811 : Forces 13 101 11 [1,8,6,0,0,3,0,4,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step78473 : Forces 13 101 10 [1,8,6,0,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step138806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138807⟩, step138808⟩, True.intro⟩, step138809⟩, True.intro⟩, step138810⟩, step138811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37221 : Forces 13 101 9 [1,8,6,0,0,3,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step78473
  decide +kernel

theorem step78474 : Forces 13 101 10 [1,0,6,8,0,3,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step215902 : Forces 13 101 12 [1,9,6,8,0,3,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215903 : Forces 13 101 12 [1,9,6,8,11,3,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step215904 : Forces 13 101 12 [1,9,6,8,0,3,11,4,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step215905 : Forces 13 101 12 [1,9,6,8,0,3,0,4,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step215906 : Forces 13 101 12 [1,9,6,8,0,3,0,4,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step138812 : Forces 13 101 11 [1,9,6,8,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step215902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215903⟩, True.intro⟩, step215904⟩, True.intro⟩, step215905⟩, step215906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78475 : Forces 13 101 10 [1,9,6,8,0,3,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138812
  decide +kernel

theorem step78476 : Forces 13 101 10 [1,0,6,8,9,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step78477 : Forces 13 101 10 [1,0,6,8,0,3,9,4,0,0,5,2] [] Required := by
  refine priced 10000 [(398,p 0x1964c4a0624e312626414820a31a3082),(221,p 0x32a92940d14a40e1882),(708,p 0x32992940d14a40e1882),(222,p 0xca64a5018a50e1882),(354,p 0x55325280e1882)] ?_
  decide +kernel

theorem step78478 : Forces 13 101 10 [1,0,6,8,0,3,0,4,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622314818a3122082),(1,p 0x19314914a41324e622314818a3122082)] ?_
  decide +kernel

theorem step78479 : Forces 13 101 10 [1,0,6,8,0,3,0,4,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step37222 : Forces 13 101 9 [1,0,6,8,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step78474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78475⟩, True.intro⟩, True.intro⟩, step78476⟩, True.intro⟩, step78477⟩, True.intro⟩, step78478⟩, step78479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78480 : Forces 13 101 10 [1,0,6,0,8,3,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step308714 : Forces 13 101 13 [1,9,6,0,8,3,0,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308715 : Forces 13 101 13 [1,9,6,12,8,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step308716 : Forces 13 101 13 [1,9,6,0,8,3,12,4,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step308717 : Forces 13 101 13 [1,9,6,0,8,3,0,4,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step380792 : Forces 13 101 14 [1,9,6,0,8,3,0,4,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380793 : Forces 13 101 14 [1,9,6,13,8,3,0,4,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step380794 : Forces 13 101 14 [1,9,6,0,8,3,13,4,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step380795 : Forces 13 101 14 [1,9,6,0,8,3,0,4,13,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step308718 : Forces 13 101 13 [1,9,6,0,8,3,0,4,0,12,5,2] [] Required := by
  refine splitGap ?_ step380792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380793⟩, True.intro⟩, True.intro⟩, step380794⟩, True.intro⟩, step380795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215907 : Forces 13 101 12 [1,9,6,0,8,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step308714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308715⟩, True.intro⟩, True.intro⟩, step308716⟩, True.intro⟩, step308717⟩, step308718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138813 : Forces 13 101 11 [1,9,6,0,8,3,0,4,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step215907
  decide +kernel

theorem step78481 : Forces 13 101 10 [1,9,6,0,8,3,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138813
  decide +kernel

theorem step78482 : Forces 13 101 10 [1,0,6,9,8,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step78483 : Forces 13 101 10 [1,0,6,0,8,3,9,4,0,0,5,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step78484 : Forces 13 101 10 [1,0,6,0,8,3,0,4,9,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step138814 : Forces 13 101 11 [1,0,6,0,8,3,0,4,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138815 : Forces 13 101 11 [1,10,6,0,8,3,0,4,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step138816 : Forces 13 101 11 [1,0,6,10,8,3,0,4,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step138817 : Forces 13 101 11 [1,0,6,0,8,3,10,4,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step138818 : Forces 13 101 11 [1,0,6,0,8,3,0,4,10,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step78485 : Forces 13 101 10 [1,0,6,0,8,3,0,4,0,9,5,2] [] Required := by
  refine splitGap ?_ step138814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138815⟩, True.intro⟩, step138816⟩, True.intro⟩, True.intro⟩, step138817⟩, True.intro⟩, step138818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37223 : Forces 13 101 9 [1,0,6,0,8,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step78480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78481⟩, True.intro⟩, step78482⟩, True.intro⟩, True.intro⟩, step78483⟩, True.intro⟩, step78484⟩, step78485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37224 : Forces 13 101 9 [1,0,6,0,0,3,8,4,0,0,5,2] [] Required := by
  refine priced 9999 [(431,p 0x32c98940c49c624c4d120831a3082),(172,p 0x32a92940949c4a4c3491083122082),(518,p 0xca64a5034910830e1882),(129,p 0xba64a5034910830e1882),(517,p 0x2e4a5234910830e1882)] ?_
  decide +kernel

theorem step78486 : Forces 13 101 10 [1,0,6,0,0,3,0,4,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step215908 : Forces 13 101 12 [1,9,6,0,0,3,0,4,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step380796 : Forces 13 101 14 [1,9,6,11,0,3,0,4,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380797 : Forces 13 101 14 [1,9,6,11,13,3,0,4,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380798 : Forces 13 101 14 [1,9,6,11,0,3,13,4,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step380799 : Forces 13 101 14 [1,9,6,11,0,3,0,4,8,13,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step308719 : Forces 13 101 13 [1,9,6,11,0,3,0,4,8,0,5,2] [] Required := by
  refine splitGap ?_ step380796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380797⟩, True.intro⟩, step380798⟩, True.intro⟩, True.intro⟩, step380799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215909 : Forces 13 101 12 [1,9,6,11,0,3,0,4,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step308719
  decide +kernel

theorem step215910 : Forces 13 101 12 [1,9,6,0,11,3,0,4,8,0,5,2] [] Required := by
  refine priced 9999 [(123,p 0xc98a48c520992730939478c41862083102),(124,p 0xc98a48c520992730939468c41862083102),(741,p 0xc98a48c520992730939468c41842082102),(123,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step215911 : Forces 13 101 12 [1,9,6,0,0,3,11,4,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step215912 : Forces 13 101 12 [1,9,6,0,0,3,0,4,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step138819 : Forces 13 101 11 [1,9,6,0,0,3,0,4,8,0,5,2] [] Required := by
  refine splitGap ?_ step215908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215909⟩, step215910⟩, True.intro⟩, step215911⟩, True.intro⟩, True.intro⟩, step215912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78487 : Forces 13 101 10 [1,9,6,0,0,3,0,4,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138819
  decide +kernel

theorem step78488 : Forces 13 101 10 [1,0,6,9,0,3,0,4,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622314818a3122082),(1,p 0x19314914a41324e622314818a3122082)] ?_
  decide +kernel

theorem step78489 : Forces 13 101 10 [1,0,6,0,9,3,0,4,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step78490 : Forces 13 101 10 [1,0,6,0,0,3,9,4,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step78491 : Forces 13 101 10 [1,0,6,0,0,3,0,4,8,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37225 : Forces 13 101 9 [1,0,6,0,0,3,0,4,8,0,5,2] [] Required := by
  refine splitGap ?_ step78486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78487⟩, True.intro⟩, step78488⟩, step78489⟩, True.intro⟩, step78490⟩, True.intro⟩, True.intro⟩, step78491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78492 : Forces 13 101 10 [1,0,6,0,0,3,0,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78493 : Forces 13 101 10 [1,9,6,0,0,3,0,4,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step78494 : Forces 13 101 10 [1,0,6,9,0,3,0,4,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step138820 : Forces 13 101 11 [1,0,6,0,9,3,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step420323 : Forces 13 101 15 [1,10,6,0,9,3,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450703 : Forces 13 101 19 [1,10,6,14,9,3,0,4,0,8,5,2] [18] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450704 : Forces 13 101 19 [1,10,6,14,9,3,18,4,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step450705 : Forces 13 101 19 [1,10,6,14,9,3,0,4,18,8,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step449994 : Forces 13 101 18 [1,10,6,14,9,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step450703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450704⟩, True.intro⟩, step450705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447176 : Forces 13 101 17 [1,10,6,14,9,3,0,4,0,8,5,2] [] Required := by
  refine advance 0 3 ?_ step449994
  decide +kernel

theorem step439392 : Forces 13 101 16 [1,10,6,14,9,3,0,4,0,8,5,2] [] Required := by
  refine advance 1 3 ?_ step447176
  decide +kernel

theorem step420324 : Forces 13 101 15 [1,10,6,14,9,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step439392
  decide +kernel

theorem step420325 : Forces 13 101 15 [1,10,6,0,9,3,14,4,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step420326 : Forces 13 101 15 [1,10,6,0,9,3,0,4,14,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step380800 : Forces 13 101 14 [1,10,6,0,9,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step420323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420324⟩, True.intro⟩, True.intro⟩, step420325⟩, True.intro⟩, step420326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308720 : Forces 13 101 13 [1,10,6,0,9,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step380800
  decide +kernel

theorem step215913 : Forces 13 101 12 [1,10,6,0,9,3,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step308720
  decide +kernel

theorem step138821 : Forces 13 101 11 [1,10,6,0,9,3,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step215913
  decide +kernel

theorem step138822 : Forces 13 101 11 [1,0,6,10,9,3,0,4,0,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138823 : Forces 13 101 11 [1,0,6,0,9,3,10,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138824 : Forces 13 101 11 [1,0,6,0,9,3,0,4,10,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step78495 : Forces 13 101 10 [1,0,6,0,9,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step138820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138821⟩, True.intro⟩, step138822⟩, True.intro⟩, True.intro⟩, step138823⟩, True.intro⟩, step138824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78496 : Forces 13 101 10 [1,0,6,0,0,3,9,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step78497 : Forces 13 101 10 [1,0,6,0,0,3,0,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37226 : Forces 13 101 9 [1,0,6,0,0,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step78492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78493⟩, True.intro⟩, step78494⟩, step78495⟩, True.intro⟩, step78496⟩, True.intro⟩, step78497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16704 : Forces 13 101 8 [1,0,6,0,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step37220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37221⟩, True.intro⟩, step37222⟩, step37223⟩, True.intro⟩, step37224⟩, True.intro⟩, step37225⟩, step37226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7705 : Forces 13 101 7 [1,0,6,0,0,3,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16704
  decide +kernel

theorem step37227 : Forces 13 101 9 [1,0,0,6,0,3,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step138825 : Forces 13 101 11 [1,8,0,6,0,3,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215914 : Forces 13 101 12 [1,8,10,6,0,3,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215915 : Forces 13 101 12 [1,8,10,6,11,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step215916 : Forces 13 101 12 [1,8,10,6,0,3,11,4,0,0,5,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step308721 : Forces 13 101 13 [1,8,10,6,0,3,0,4,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308722 : Forces 13 101 13 [1,8,10,6,12,3,0,4,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308723 : Forces 13 101 13 [1,8,10,6,0,3,12,4,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step308724 : Forces 13 101 13 [1,8,10,6,0,3,0,4,11,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step215917 : Forces 13 101 12 [1,8,10,6,0,3,0,4,11,0,5,2] [] Required := by
  refine splitGap ?_ step308721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308722⟩, True.intro⟩, step308723⟩, True.intro⟩, True.intro⟩, step308724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215918 : Forces 13 101 12 [1,8,10,6,0,3,0,4,0,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step138826 : Forces 13 101 11 [1,8,10,6,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step215914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215915⟩, True.intro⟩, step215916⟩, True.intro⟩, step215917⟩, step215918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138827 : Forces 13 101 11 [1,8,0,6,10,3,0,4,0,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step215919 : Forces 13 101 12 [1,8,0,6,0,3,10,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215920 : Forces 13 101 12 [1,8,11,6,0,3,10,4,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step215921 : Forces 13 101 12 [1,8,0,6,11,3,10,4,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step308725 : Forces 13 101 13 [1,8,0,6,0,3,10,4,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308726 : Forces 13 101 13 [1,8,12,6,0,3,10,4,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step308727 : Forces 13 101 13 [1,8,0,6,12,3,10,4,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308728 : Forces 13 101 13 [1,8,0,6,0,3,10,4,11,12,5,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step215922 : Forces 13 101 12 [1,8,0,6,0,3,10,4,11,0,5,2] [] Required := by
  refine splitGap ?_ step308725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308726⟩, True.intro⟩, step308727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308729 : Forces 13 101 13 [1,8,0,6,0,3,10,4,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308730 : Forces 13 101 13 [1,8,12,6,0,3,10,4,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step308731 : Forces 13 101 13 [1,8,0,6,12,3,10,4,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step308732 : Forces 13 101 13 [1,8,0,6,0,3,10,4,12,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step215923 : Forces 13 101 12 [1,8,0,6,0,3,10,4,0,11,5,2] [] Required := by
  refine splitGap ?_ step308729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308730⟩, True.intro⟩, step308731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138828 : Forces 13 101 11 [1,8,0,6,0,3,10,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step215919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215920⟩, True.intro⟩, step215921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215922⟩, step215923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215924 : Forces 13 101 12 [1,8,0,6,0,3,0,4,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308733 : Forces 13 101 13 [1,8,11,6,0,3,0,4,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308734 : Forces 13 101 13 [1,8,11,6,12,3,0,4,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step308735 : Forces 13 101 13 [1,8,11,6,0,3,12,4,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step308736 : Forces 13 101 13 [1,8,11,6,0,3,0,4,10,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step215925 : Forces 13 101 12 [1,8,11,6,0,3,0,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step308733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308734⟩, True.intro⟩, step308735⟩, True.intro⟩, True.intro⟩, step308736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215926 : Forces 13 101 12 [1,8,0,6,11,3,0,4,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step215927 : Forces 13 101 12 [1,8,0,6,0,3,11,4,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step215928 : Forces 13 101 12 [1,8,0,6,0,3,0,4,10,11,5,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138829 : Forces 13 101 11 [1,8,0,6,0,3,0,4,10,0,5,2] [] Required := by
  refine splitGap ?_ step215924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215925⟩, True.intro⟩, step215926⟩, True.intro⟩, step215927⟩, True.intro⟩, True.intro⟩, step215928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215929 : Forces 13 101 12 [1,8,0,6,0,3,0,4,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215930 : Forces 13 101 12 [1,8,11,6,0,3,0,4,0,10,5,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step215931 : Forces 13 101 12 [1,8,0,6,11,3,0,4,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215932 : Forces 13 101 12 [1,8,0,6,0,3,11,4,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215933 : Forces 13 101 12 [1,8,0,6,0,3,0,4,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138830 : Forces 13 101 11 [1,8,0,6,0,3,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step215929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215930⟩, True.intro⟩, step215931⟩, True.intro⟩, step215932⟩, True.intro⟩, step215933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78498 : Forces 13 101 10 [1,8,0,6,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step138825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138826⟩, True.intro⟩, step138827⟩, True.intro⟩, step138828⟩, True.intro⟩, step138829⟩, step138830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37228 : Forces 13 101 9 [1,8,0,6,0,3,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step78498
  decide +kernel

theorem step78499 : Forces 13 101 10 [1,0,8,6,0,3,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step215934 : Forces 13 101 12 [1,9,8,6,0,3,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215935 : Forces 13 101 12 [1,9,8,6,11,3,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step215936 : Forces 13 101 12 [1,9,8,6,0,3,11,4,0,0,5,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step308737 : Forces 13 101 13 [1,9,8,6,0,3,0,4,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308738 : Forces 13 101 13 [1,9,8,6,12,3,0,4,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308739 : Forces 13 101 13 [1,9,8,6,0,3,12,4,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step308740 : Forces 13 101 13 [1,9,8,6,0,3,0,4,11,12,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step215937 : Forces 13 101 12 [1,9,8,6,0,3,0,4,11,0,5,2] [] Required := by
  refine splitGap ?_ step308737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308738⟩, True.intro⟩, step308739⟩, True.intro⟩, True.intro⟩, step308740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215938 : Forces 13 101 12 [1,9,8,6,0,3,0,4,0,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step138831 : Forces 13 101 11 [1,9,8,6,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step215934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215935⟩, True.intro⟩, step215936⟩, True.intro⟩, step215937⟩, step215938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78500 : Forces 13 101 10 [1,9,8,6,0,3,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138831
  decide +kernel

theorem step78501 : Forces 13 101 10 [1,0,8,6,9,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step78502 : Forces 13 101 10 [1,0,8,6,0,3,9,4,0,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e312626414820a31a3082),(384,p 0x655252812938d18a4122082),(193,p 0x32a92940d18a4122082),(384,p 0x32a92940d14a4122082),(192,p 0x1725290a1082)] ?_
  decide +kernel

theorem step78503 : Forces 13 101 10 [1,0,8,6,0,3,0,4,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622314818a3122082),(1,p 0x19314914a41324e622314818a3122082)] ?_
  decide +kernel

theorem step78504 : Forces 13 101 10 [1,0,8,6,0,3,0,4,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step37229 : Forces 13 101 9 [1,0,8,6,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step78499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78500⟩, True.intro⟩, True.intro⟩, step78501⟩, True.intro⟩, step78502⟩, True.intro⟩, step78503⟩, step78504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37230 : Forces 13 101 9 [1,0,0,6,8,3,0,4,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step37231 : Forces 13 101 9 [1,0,0,6,0,3,8,4,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x32c98940c49c624c4c829089a3082),(1177,p 0xa52838a1082),(588,p 0x38a1082)] ?_
  decide +kernel

theorem step37232 : Forces 13 101 9 [1,0,0,6,0,3,0,4,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step78505 : Forces 13 101 10 [1,0,0,6,0,3,0,4,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step215939 : Forces 13 101 12 [1,9,0,6,0,3,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308741 : Forces 13 101 13 [1,9,11,6,0,3,0,4,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step308742 : Forces 13 101 13 [1,9,11,6,12,3,0,4,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308743 : Forces 13 101 13 [1,9,11,6,0,3,12,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308744 : Forces 13 101 13 [1,9,11,6,0,3,0,4,12,8,5,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step215940 : Forces 13 101 12 [1,9,11,6,0,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step308741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308742⟩, True.intro⟩, step308743⟩, True.intro⟩, step308744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308745 : Forces 13 101 13 [1,9,0,6,11,3,0,4,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308746 : Forces 13 101 13 [1,9,12,6,11,3,0,4,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0a92730839441c8),(1,p 0x64c4a0990730839441c8)] ?_
  decide +kernel

theorem step308747 : Forces 13 101 13 [1,9,0,6,11,3,12,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308748 : Forces 13 101 13 [1,9,0,6,11,3,0,4,12,8,5,2] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step215941 : Forces 13 101 12 [1,9,0,6,11,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step308745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308747⟩, True.intro⟩, step308748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215942 : Forces 13 101 12 [1,9,0,6,0,3,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step215943 : Forces 13 101 12 [1,9,0,6,0,3,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step138832 : Forces 13 101 11 [1,9,0,6,0,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step215939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215940⟩, True.intro⟩, step215941⟩, True.intro⟩, step215942⟩, True.intro⟩, step215943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78506 : Forces 13 101 10 [1,9,0,6,0,3,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step138832
  decide +kernel

theorem step78507 : Forces 13 101 10 [1,0,9,6,0,3,0,4,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step78508 : Forces 13 101 10 [1,0,0,6,9,3,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step78509 : Forces 13 101 10 [1,0,0,6,0,3,9,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step78510 : Forces 13 101 10 [1,0,0,6,0,3,0,4,9,8,5,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37233 : Forces 13 101 9 [1,0,0,6,0,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step78505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78506⟩, step78507⟩, True.intro⟩, step78508⟩, True.intro⟩, step78509⟩, True.intro⟩, step78510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16705 : Forces 13 101 8 [1,0,0,6,0,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step37227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37228⟩, step37229⟩, True.intro⟩, step37230⟩, True.intro⟩, step37231⟩, True.intro⟩, step37232⟩, step37233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7706 : Forces 13 101 7 [1,0,0,6,0,3,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16705
  decide +kernel

end Pure13L101

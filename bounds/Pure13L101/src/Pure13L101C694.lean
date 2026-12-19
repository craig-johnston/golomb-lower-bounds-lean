import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30911 : Forces 13 101 9 [1,0,6,0,0,4,0,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step30912 : Forces 13 101 9 [1,8,6,0,0,4,0,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30913 : Forces 13 101 9 [1,0,6,8,0,4,0,0,0,7,2,3] [] Required := by
  refine priced 10003 [(185,p 0x195d320e61e394818a3122082),(371,p 0x195d320e61e314818a3122082),(185,p 0x194d120e61e314818a3122082),(926,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step30914 : Forces 13 101 9 [1,0,6,0,8,4,0,0,0,7,2,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step30915 : Forces 13 101 9 [1,0,6,0,0,4,8,0,0,7,2,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step120488 : Forces 13 101 11 [1,0,6,0,0,4,0,8,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step120489 : Forces 13 101 11 [1,10,6,0,0,4,0,8,0,7,2,3] [] Required := by
  refine priced 10000 [(909,p 0xc98941120e61e68841842082102),(2727,p 0x12948f1ce61a2108),(1819,p 0x2108)] ?_
  decide +kernel

theorem step191784 : Forces 13 101 12 [1,0,6,10,0,4,0,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step191785 : Forces 13 101 12 [1,11,6,10,0,4,0,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step191786 : Forces 13 101 12 [1,0,6,10,11,4,0,8,0,7,2,3] [] Required := by
  refine priced 9999 [(385,p 0x3262504c939841ca1ce4162882),(384,p 0x32525044839841ca1ce4122082),(769,p 0x1925282241cc1ce5122082)] ?_
  decide +kernel

theorem step363536 : Forces 13 101 14 [1,0,6,10,0,4,11,8,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step363537 : Forces 13 101 14 [1,13,6,10,0,4,11,8,0,7,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363538 : Forces 13 101 14 [1,0,6,10,13,4,11,8,0,7,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step363539 : Forces 13 101 14 [1,0,6,10,0,4,11,8,13,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step279785 : Forces 13 101 13 [1,0,6,10,0,4,11,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step363536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step363537⟩, True.intro⟩, True.intro⟩, step363538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191787 : Forces 13 101 12 [1,0,6,10,0,4,11,8,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step279785
  decide +kernel

theorem step191788 : Forces 13 101 12 [1,0,6,10,0,4,0,8,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step120490 : Forces 13 101 11 [1,0,6,10,0,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step191784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191785⟩, True.intro⟩, True.intro⟩, step191786⟩, True.intro⟩, step191787⟩, True.intro⟩, step191788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191789 : Forces 13 101 12 [1,0,6,0,10,4,0,8,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step191790 : Forces 13 101 12 [1,11,6,0,10,4,0,8,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step191791 : Forces 13 101 12 [1,0,6,11,10,4,0,8,0,7,2,3] [] Required := by
  refine priced 9999 [(385,p 0x3262504c939841ca1ce4162882),(384,p 0x32525044839841ca1ce4122082),(769,p 0x1925282241cc1ce5122082)] ?_
  decide +kernel

theorem step191792 : Forces 13 101 12 [1,0,6,0,10,4,11,8,0,7,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940d10830e1882)] ?_
  decide +kernel

theorem step191793 : Forces 13 101 12 [1,0,6,0,10,4,0,8,11,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step120491 : Forces 13 101 11 [1,0,6,0,10,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step191789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191790⟩, True.intro⟩, step191791⟩, True.intro⟩, True.intro⟩, step191792⟩, True.intro⟩, step191793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120492 : Forces 13 101 11 [1,0,6,0,0,4,10,8,0,7,2,3] [] Required := by
  refine priced 9998 [(694,p 0xc98940a49c4a4c44f1883122082),(139,p 0x64b4a04a4e44f1883122082),(1250,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step120493 : Forces 13 101 11 [1,0,6,0,0,4,0,8,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step65496 : Forces 13 101 10 [1,0,6,0,0,4,0,8,0,7,2,3] [] Required := by
  refine splitGap ?_ step120488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120489⟩, True.intro⟩, step120490⟩, step120491⟩, True.intro⟩, step120492⟩, True.intro⟩, step120493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30916 : Forces 13 101 9 [1,0,6,0,0,4,0,8,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65496
  decide +kernel

theorem step30917 : Forces 13 101 9 [1,0,6,0,0,4,0,0,8,7,2,3] [] Required := by
  refine priced 10000 [(102,p 0xcae49cc44f1c83122082),(306,p 0xca641cc3cd1883122082),(408,p 0x9a641cc3cd1483122082),(102,p 0x9a641cc3cd1083122082),(102,p 0x9a241cc3cd10830e1882),(307,p 0x9a241cc34d10830e1882),(714,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step14111 : Forces 13 101 8 [1,0,6,0,0,4,0,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30912⟩, True.intro⟩, step30913⟩, step30914⟩, True.intro⟩, step30915⟩, step30916⟩, step30917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14112 : Forces 13 101 8 [1,0,0,6,0,4,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step65497 : Forces 13 101 10 [1,7,0,6,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120494 : Forces 13 101 11 [1,7,9,6,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step120495 : Forces 13 101 11 [1,7,9,6,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step120496 : Forces 13 101 11 [1,7,9,6,0,4,10,0,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061a3148)] ?_
  decide +kernel

theorem step120497 : Forces 13 101 11 [1,7,9,6,0,4,0,10,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step191794 : Forces 13 101 12 [1,7,9,6,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191795 : Forces 13 101 12 [1,7,9,6,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step191796 : Forces 13 101 12 [1,7,9,6,0,4,11,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step279786 : Forces 13 101 13 [1,7,9,6,0,4,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279787 : Forces 13 101 13 [1,7,9,6,12,4,0,11,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step279788 : Forces 13 101 13 [1,7,9,6,0,4,12,11,10,0,2,3] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step279789 : Forces 13 101 13 [1,7,9,6,0,4,0,11,10,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191797 : Forces 13 101 12 [1,7,9,6,0,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279787⟩, True.intro⟩, step279788⟩, True.intro⟩, True.intro⟩, step279789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191798 : Forces 13 101 12 [1,7,9,6,0,4,0,0,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120498 : Forces 13 101 11 [1,7,9,6,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191795⟩, True.intro⟩, step191796⟩, step191797⟩, True.intro⟩, step191798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120499 : Forces 13 101 11 [1,7,9,6,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step65498 : Forces 13 101 10 [1,7,9,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120495⟩, True.intro⟩, step120496⟩, step120497⟩, step120498⟩, step120499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120500 : Forces 13 101 11 [1,7,0,6,9,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step120501 : Forces 13 101 11 [1,7,10,6,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step191799 : Forces 13 101 12 [1,7,0,6,9,4,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191800 : Forces 13 101 12 [1,7,11,6,9,4,10,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step279790 : Forces 13 101 13 [1,7,0,6,9,4,10,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279791 : Forces 13 101 13 [1,7,12,6,9,4,10,11,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step279792 : Forces 13 101 13 [1,7,0,6,9,4,10,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step279793 : Forces 13 101 13 [1,7,0,6,9,4,10,11,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191801 : Forces 13 101 12 [1,7,0,6,9,4,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step279790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279792⟩, step279793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279794 : Forces 13 101 13 [1,7,0,6,9,4,10,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279795 : Forces 13 101 13 [1,7,12,6,9,4,10,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step279796 : Forces 13 101 13 [1,7,0,6,9,4,10,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step279797 : Forces 13 101 13 [1,7,0,6,9,4,10,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191802 : Forces 13 101 12 [1,7,0,6,9,4,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279796⟩, True.intro⟩, step279797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191803 : Forces 13 101 12 [1,7,0,6,9,4,10,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120502 : Forces 13 101 11 [1,7,0,6,9,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191801⟩, step191802⟩, step191803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191804 : Forces 13 101 12 [1,7,0,6,9,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191805 : Forces 13 101 12 [1,7,11,6,9,4,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step191806 : Forces 13 101 12 [1,7,0,6,9,4,11,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step279798 : Forces 13 101 13 [1,7,0,6,9,4,0,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279799 : Forces 13 101 13 [1,7,12,6,9,4,0,10,11,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step411397 : Forces 13 101 15 [1,7,0,6,9,4,12,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411398 : Forces 13 101 15 [1,7,14,6,9,4,12,10,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step411399 : Forces 13 101 15 [1,7,0,6,9,4,12,10,11,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step363540 : Forces 13 101 14 [1,7,0,6,9,4,12,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step411397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279800 : Forces 13 101 13 [1,7,0,6,9,4,12,10,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363540
  decide +kernel

theorem step445666 : Forces 13 101 17 [1,7,0,6,9,4,0,10,11,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step445667 : Forces 13 101 17 [1,7,16,6,9,4,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step445668 : Forces 13 101 17 [1,7,0,6,9,4,16,10,11,12,2,3] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step435511 : Forces 13 101 16 [1,7,0,6,9,4,0,10,11,12,2,3] [] Required := by
  refine splitGap ?_ step445666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411400 : Forces 13 101 15 [1,7,0,6,9,4,0,10,11,12,2,3] [] Required := by
  refine advance 3 5 ?_ step435511
  decide +kernel

theorem step363541 : Forces 13 101 14 [1,7,0,6,9,4,0,10,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411400
  decide +kernel

theorem step279801 : Forces 13 101 13 [1,7,0,6,9,4,0,10,11,12,2,3] [] Required := by
  refine advance 4 6 ?_ step363541
  decide +kernel

theorem step191807 : Forces 13 101 12 [1,7,0,6,9,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279800⟩, True.intro⟩, True.intro⟩, step279801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191808 : Forces 13 101 12 [1,7,0,6,9,4,0,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120503 : Forces 13 101 11 [1,7,0,6,9,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191806⟩, True.intro⟩, step191807⟩, step191808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191809 : Forces 13 101 12 [1,7,0,6,9,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191810 : Forces 13 101 12 [1,7,11,6,9,4,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step191811 : Forces 13 101 12 [1,7,0,6,9,4,11,0,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step279802 : Forces 13 101 13 [1,7,0,6,9,4,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279803 : Forces 13 101 13 [1,7,12,6,9,4,0,11,10,0,2,3] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step411401 : Forces 13 101 15 [1,7,0,6,9,4,12,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411402 : Forces 13 101 15 [1,7,14,6,9,4,12,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step411403 : Forces 13 101 15 [1,7,0,6,9,4,12,11,10,14,2,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step363542 : Forces 13 101 14 [1,7,0,6,9,4,12,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279804 : Forces 13 101 13 [1,7,0,6,9,4,12,11,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363542
  decide +kernel

theorem step445669 : Forces 13 101 17 [1,7,0,6,9,4,0,11,10,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step445670 : Forces 13 101 17 [1,7,16,6,9,4,0,11,10,12,2,3] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step445671 : Forces 13 101 17 [1,7,0,6,9,4,16,11,10,12,2,3] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step435512 : Forces 13 101 16 [1,7,0,6,9,4,0,11,10,12,2,3] [] Required := by
  refine splitGap ?_ step445669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411404 : Forces 13 101 15 [1,7,0,6,9,4,0,11,10,12,2,3] [] Required := by
  refine advance 3 5 ?_ step435512
  decide +kernel

theorem step363543 : Forces 13 101 14 [1,7,0,6,9,4,0,11,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411404
  decide +kernel

theorem step279805 : Forces 13 101 13 [1,7,0,6,9,4,0,11,10,12,2,3] [] Required := by
  refine advance 4 6 ?_ step363543
  decide +kernel

theorem step191812 : Forces 13 101 12 [1,7,0,6,9,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279804⟩, True.intro⟩, True.intro⟩, step279805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191813 : Forces 13 101 12 [1,7,0,6,9,4,0,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120504 : Forces 13 101 11 [1,7,0,6,9,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191811⟩, step191812⟩, True.intro⟩, step191813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120505 : Forces 13 101 11 [1,7,0,6,9,4,0,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step65499 : Forces 13 101 10 [1,7,0,6,9,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120502⟩, step120503⟩, step120504⟩, step120505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120506 : Forces 13 101 11 [1,7,0,6,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step191814 : Forces 13 101 12 [1,7,10,6,0,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step191815 : Forces 13 101 12 [1,7,10,6,11,4,9,0,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step191816 : Forces 13 101 12 [1,7,10,6,0,4,9,11,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step279806 : Forces 13 101 13 [1,7,10,6,0,4,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279807 : Forces 13 101 13 [1,7,10,6,12,4,9,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279808 : Forces 13 101 13 [1,7,10,6,0,4,9,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step279809 : Forces 13 101 13 [1,7,10,6,0,4,9,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191817 : Forces 13 101 12 [1,7,10,6,0,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279807⟩, True.intro⟩, True.intro⟩, step279808⟩, True.intro⟩, step279809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191818 : Forces 13 101 12 [1,7,10,6,0,4,9,0,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120507 : Forces 13 101 11 [1,7,10,6,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191815⟩, True.intro⟩, True.intro⟩, step191816⟩, step191817⟩, step191818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191819 : Forces 13 101 12 [1,7,0,6,10,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191820 : Forces 13 101 12 [1,7,11,6,10,4,9,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step191821 : Forces 13 101 12 [1,7,0,6,10,4,9,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step279810 : Forces 13 101 13 [1,7,0,6,10,4,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279811 : Forces 13 101 13 [1,7,12,6,10,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step279812 : Forces 13 101 13 [1,7,0,6,10,4,9,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step279813 : Forces 13 101 13 [1,7,0,6,10,4,9,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191822 : Forces 13 101 12 [1,7,0,6,10,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279812⟩, True.intro⟩, step279813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191823 : Forces 13 101 12 [1,7,0,6,10,4,9,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step120508 : Forces 13 101 11 [1,7,0,6,10,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191821⟩, step191822⟩, step191823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191824 : Forces 13 101 12 [1,7,0,6,0,4,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191825 : Forces 13 101 12 [1,7,11,6,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279814 : Forces 13 101 13 [1,7,0,6,11,4,9,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279815 : Forces 13 101 13 [1,7,12,6,11,4,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step411405 : Forces 13 101 15 [1,7,0,6,11,4,9,10,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411406 : Forces 13 101 15 [1,7,14,6,11,4,9,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step411407 : Forces 13 101 15 [1,7,0,6,11,4,9,10,12,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363544 : Forces 13 101 14 [1,7,0,6,11,4,9,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step411405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279816 : Forces 13 101 13 [1,7,0,6,11,4,9,10,12,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363544
  decide +kernel

theorem step279817 : Forces 13 101 13 [1,7,0,6,11,4,9,10,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191826 : Forces 13 101 12 [1,7,0,6,11,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step279814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279816⟩, step279817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279818 : Forces 13 101 13 [1,7,0,6,0,4,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279819 : Forces 13 101 13 [1,7,12,6,0,4,9,10,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step411408 : Forces 13 101 15 [1,7,0,6,12,4,9,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411409 : Forces 13 101 15 [1,7,14,6,12,4,9,10,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step411410 : Forces 13 101 15 [1,7,0,6,12,4,9,10,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363545 : Forces 13 101 14 [1,7,0,6,12,4,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step411408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279820 : Forces 13 101 13 [1,7,0,6,12,4,9,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363545
  decide +kernel

theorem step279821 : Forces 13 101 13 [1,7,0,6,0,4,9,10,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step191827 : Forces 13 101 12 [1,7,0,6,0,4,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279819⟩, True.intro⟩, step279820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191828 : Forces 13 101 12 [1,7,0,6,0,4,9,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120509 : Forces 13 101 11 [1,7,0,6,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191825⟩, True.intro⟩, step191826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191827⟩, step191828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191829 : Forces 13 101 12 [1,7,0,6,0,4,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279822 : Forces 13 101 13 [1,7,11,6,0,4,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279823 : Forces 13 101 13 [1,7,11,6,12,4,9,0,10,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step279824 : Forces 13 101 13 [1,7,11,6,0,4,9,12,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step279825 : Forces 13 101 13 [1,7,11,6,0,4,9,0,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191830 : Forces 13 101 12 [1,7,11,6,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279823⟩, True.intro⟩, True.intro⟩, step279824⟩, True.intro⟩, step279825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279826 : Forces 13 101 13 [1,7,0,6,11,4,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279827 : Forces 13 101 13 [1,7,12,6,11,4,9,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step279828 : Forces 13 101 13 [1,7,0,6,11,4,9,12,10,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step279829 : Forces 13 101 13 [1,7,0,6,11,4,9,0,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191831 : Forces 13 101 12 [1,7,0,6,11,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279828⟩, True.intro⟩, step279829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279830 : Forces 13 101 13 [1,7,0,6,0,4,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279831 : Forces 13 101 13 [1,7,12,6,0,4,9,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step411411 : Forces 13 101 15 [1,7,0,6,12,4,9,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411412 : Forces 13 101 15 [1,7,14,6,12,4,9,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step411413 : Forces 13 101 15 [1,7,0,6,12,4,9,11,10,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step363546 : Forces 13 101 14 [1,7,0,6,12,4,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279832 : Forces 13 101 13 [1,7,0,6,12,4,9,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363546
  decide +kernel

theorem step279833 : Forces 13 101 13 [1,7,0,6,0,4,9,11,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step191832 : Forces 13 101 12 [1,7,0,6,0,4,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279831⟩, True.intro⟩, step279832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191833 : Forces 13 101 12 [1,7,0,6,0,4,9,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120510 : Forces 13 101 11 [1,7,0,6,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191830⟩, True.intro⟩, step191831⟩, True.intro⟩, True.intro⟩, step191832⟩, True.intro⟩, step191833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191834 : Forces 13 101 12 [1,7,0,6,0,4,9,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step191835 : Forces 13 101 12 [1,7,11,6,0,4,9,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step191836 : Forces 13 101 12 [1,7,0,6,11,4,9,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step411414 : Forces 13 101 15 [1,7,0,6,0,4,9,11,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step411415 : Forces 13 101 15 [1,7,14,6,0,4,9,11,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step411416 : Forces 13 101 15 [1,7,0,6,14,4,9,11,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step411417 : Forces 13 101 15 [1,7,0,6,0,4,9,11,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step363547 : Forces 13 101 14 [1,7,0,6,0,4,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step411414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411415⟩, True.intro⟩, step411416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279834 : Forces 13 101 13 [1,7,0,6,0,4,9,11,0,10,2,3] [] Required := by
  refine advance 5 7 ?_ step363547
  decide +kernel

theorem step191837 : Forces 13 101 12 [1,7,0,6,0,4,9,11,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step279834
  decide +kernel

theorem step411418 : Forces 13 101 15 [1,7,0,6,0,4,9,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411419 : Forces 13 101 15 [1,7,14,6,0,4,9,0,11,10,2,3] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step411420 : Forces 13 101 15 [1,7,0,6,14,4,9,0,11,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step411421 : Forces 13 101 15 [1,7,0,6,0,4,9,14,11,10,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step363548 : Forces 13 101 14 [1,7,0,6,0,4,9,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step411418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411419⟩, True.intro⟩, step411420⟩, True.intro⟩, True.intro⟩, step411421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279835 : Forces 13 101 13 [1,7,0,6,0,4,9,0,11,10,2,3] [] Required := by
  refine advance 5 7 ?_ step363548
  decide +kernel

theorem step191838 : Forces 13 101 12 [1,7,0,6,0,4,9,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step279835
  decide +kernel

theorem step120511 : Forces 13 101 11 [1,7,0,6,0,4,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step191834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191835⟩, True.intro⟩, step191836⟩, True.intro⟩, True.intro⟩, step191837⟩, step191838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65500 : Forces 13 101 10 [1,7,0,6,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120507⟩, True.intro⟩, step120508⟩, True.intro⟩, True.intro⟩, step120509⟩, step120510⟩, step120511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120512 : Forces 13 101 11 [1,7,0,6,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191839 : Forces 13 101 12 [1,7,10,6,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191840 : Forces 13 101 12 [1,7,10,6,11,4,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step191841 : Forces 13 101 12 [1,7,10,6,0,4,11,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step279836 : Forces 13 101 13 [1,7,10,6,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279837 : Forces 13 101 13 [1,7,10,6,12,4,0,9,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279838 : Forces 13 101 13 [1,7,10,6,0,4,12,9,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step279839 : Forces 13 101 13 [1,7,10,6,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191842 : Forces 13 101 12 [1,7,10,6,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279837⟩, True.intro⟩, step279838⟩, True.intro⟩, True.intro⟩, step279839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191843 : Forces 13 101 12 [1,7,10,6,0,4,0,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120513 : Forces 13 101 11 [1,7,10,6,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191840⟩, True.intro⟩, step191841⟩, True.intro⟩, step191842⟩, step191843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191844 : Forces 13 101 12 [1,7,0,6,10,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191845 : Forces 13 101 12 [1,7,11,6,10,4,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191846 : Forces 13 101 12 [1,7,0,6,10,4,11,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step191847 : Forces 13 101 12 [1,7,0,6,10,4,0,9,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step191848 : Forces 13 101 12 [1,7,0,6,10,4,0,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step120514 : Forces 13 101 11 [1,7,0,6,10,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191846⟩, True.intro⟩, step191847⟩, step191848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191849 : Forces 13 101 12 [1,7,0,6,0,4,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191850 : Forces 13 101 12 [1,7,11,6,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279840 : Forces 13 101 13 [1,7,0,6,11,4,10,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279841 : Forces 13 101 13 [1,7,12,6,11,4,10,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279842 : Forces 13 101 13 [1,7,0,6,11,4,10,9,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step279843 : Forces 13 101 13 [1,7,0,6,11,4,10,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191851 : Forces 13 101 12 [1,7,0,6,11,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step279840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279842⟩, step279843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279844 : Forces 13 101 13 [1,7,0,6,0,4,10,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279845 : Forces 13 101 13 [1,7,12,6,0,4,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363549 : Forces 13 101 14 [1,7,0,6,12,4,10,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363550 : Forces 13 101 14 [1,7,13,6,12,4,10,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363551 : Forces 13 101 14 [1,7,0,6,12,4,10,9,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279846 : Forces 13 101 13 [1,7,0,6,12,4,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279847 : Forces 13 101 13 [1,7,0,6,0,4,10,9,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191852 : Forces 13 101 12 [1,7,0,6,0,4,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279845⟩, True.intro⟩, step279846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279848 : Forces 13 101 13 [1,7,0,6,0,4,10,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step279849 : Forces 13 101 13 [1,7,12,6,0,4,10,9,0,11,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279850 : Forces 13 101 13 [1,7,0,6,12,4,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279851 : Forces 13 101 13 [1,7,0,6,0,4,10,9,12,11,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step191853 : Forces 13 101 12 [1,7,0,6,0,4,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step279848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279849⟩, True.intro⟩, step279850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120515 : Forces 13 101 11 [1,7,0,6,0,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191850⟩, True.intro⟩, step191851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191852⟩, step191853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191854 : Forces 13 101 12 [1,7,0,6,0,4,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191855 : Forces 13 101 12 [1,7,11,6,0,4,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step279852 : Forces 13 101 13 [1,7,0,6,11,4,0,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279853 : Forces 13 101 13 [1,7,12,6,11,4,0,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step279854 : Forces 13 101 13 [1,7,0,6,11,4,12,9,10,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step279855 : Forces 13 101 13 [1,7,0,6,11,4,0,9,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191856 : Forces 13 101 12 [1,7,0,6,11,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step279852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279854⟩, True.intro⟩, True.intro⟩, step279855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279856 : Forces 13 101 13 [1,7,0,6,0,4,11,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279857 : Forces 13 101 13 [1,7,12,6,0,4,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363552 : Forces 13 101 14 [1,7,0,6,12,4,11,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363553 : Forces 13 101 14 [1,7,13,6,12,4,11,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step363554 : Forces 13 101 14 [1,7,0,6,12,4,11,9,10,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279858 : Forces 13 101 13 [1,7,0,6,12,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step363552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279859 : Forces 13 101 13 [1,7,0,6,0,4,11,9,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step191857 : Forces 13 101 12 [1,7,0,6,0,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step279856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279857⟩, True.intro⟩, step279858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279860 : Forces 13 101 13 [1,7,0,6,0,4,0,9,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279861 : Forces 13 101 13 [1,7,12,6,0,4,0,9,10,11,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step279862 : Forces 13 101 13 [1,7,0,6,12,4,0,9,10,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279863 : Forces 13 101 13 [1,7,0,6,0,4,12,9,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step191858 : Forces 13 101 12 [1,7,0,6,0,4,0,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step279860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279861⟩, True.intro⟩, step279862⟩, True.intro⟩, step279863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120516 : Forces 13 101 11 [1,7,0,6,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step191854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191855⟩, True.intro⟩, step191856⟩, True.intro⟩, step191857⟩, True.intro⟩, True.intro⟩, step191858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191859 : Forces 13 101 12 [1,7,0,6,0,4,0,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191860 : Forces 13 101 12 [1,7,11,6,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step191861 : Forces 13 101 12 [1,7,0,6,11,4,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191862 : Forces 13 101 12 [1,7,0,6,0,4,11,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step363555 : Forces 13 101 14 [1,7,0,6,0,4,0,9,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363556 : Forces 13 101 14 [1,7,13,6,0,4,0,9,11,10,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step363557 : Forces 13 101 14 [1,7,0,6,13,4,0,9,11,10,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step363558 : Forces 13 101 14 [1,7,0,6,0,4,13,9,11,10,2,3] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step279864 : Forces 13 101 13 [1,7,0,6,0,4,0,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step363555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363556⟩, True.intro⟩, step363557⟩, True.intro⟩, step363558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191863 : Forces 13 101 12 [1,7,0,6,0,4,0,9,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step279864
  decide +kernel

theorem step120517 : Forces 13 101 11 [1,7,0,6,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step191859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191860⟩, True.intro⟩, step191861⟩, True.intro⟩, step191862⟩, True.intro⟩, step191863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65501 : Forces 13 101 10 [1,7,0,6,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120513⟩, True.intro⟩, step120514⟩, True.intro⟩, step120515⟩, True.intro⟩, step120516⟩, step120517⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

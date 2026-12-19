import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19350 : Forces 13 101 8 [1,0,0,0,0,0,0,4,0,6,3,2] [7] Required := by
  refine priced 18 [(1,p 0x64c4a09a689e5962882),(1,p 0x6494a09a279a4922082),(1,p 0x4c94a089e69638e1882)] ?_
  decide +kernel

theorem step19351 : Forces 13 101 8 [1,7,0,0,0,0,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(127,p 0x3262505513cd2c418820c2),(506,p 0x3262504d13cd2c418820c2),(126,p 0x3262504d13cd24418820c2),(254,p 0x3262504513cd24318818c2),(126,p 0x32625045134b24318818c2),(127,p 0x89a59218c6),(3164,p 0x79a59218c6),(127,p 0x1e6962108)] ?_
  decide +kernel

theorem step43268 : Forces 13 101 9 [1,0,7,0,0,0,0,4,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step43269 : Forces 13 101 9 [1,8,7,0,0,0,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step43270 : Forces 13 101 9 [1,0,7,8,0,0,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282689e314818a3122082),(1667,p 0x44d14a50a1082),(555,p 0x1a294a)] ?_
  decide +kernel

theorem step152829 : Forces 13 101 11 [1,0,7,0,8,0,0,4,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step152830 : Forces 13 101 11 [1,10,7,0,8,0,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step152831 : Forces 13 101 11 [1,0,7,10,8,0,0,4,0,6,3,2] [] Required := by
  refine priced 20 [(2,p 0xc989415448314398818c3162882),(1,p 0x1118c60a1082),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step328806 : Forces 13 101 13 [1,0,7,0,8,10,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step328807 : Forces 13 101 13 [1,12,7,0,8,10,0,4,0,6,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step328808 : Forces 13 101 13 [1,0,7,12,8,10,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394456 : Forces 13 101 14 [1,0,7,0,8,10,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step443031 : Forces 13 101 16 [1,13,7,0,8,10,12,4,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step443032 : Forces 13 101 16 [1,13,7,15,8,10,12,4,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step443033 : Forces 13 101 16 [1,13,7,0,8,10,12,4,15,6,3,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step428395 : Forces 13 101 15 [1,13,7,0,8,10,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step443031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394457 : Forces 13 101 14 [1,13,7,0,8,10,12,4,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step428395
  decide +kernel

theorem step428396 : Forces 13 101 15 [1,0,7,13,8,10,12,4,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step428397 : Forces 13 101 15 [1,14,7,13,8,10,12,4,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step428398 : Forces 13 101 15 [1,0,7,13,8,10,12,4,14,6,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step394458 : Forces 13 101 14 [1,0,7,13,8,10,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step428396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step428397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394459 : Forces 13 101 14 [1,0,7,0,8,10,12,4,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step328809 : Forces 13 101 13 [1,0,7,0,8,10,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394457⟩, True.intro⟩, step394458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328810 : Forces 13 101 13 [1,0,7,0,8,10,0,4,12,6,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step233723 : Forces 13 101 12 [1,0,7,0,8,10,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328807⟩, True.intro⟩, step328808⟩, True.intro⟩, True.intro⟩, step328809⟩, True.intro⟩, step328810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152832 : Forces 13 101 11 [1,0,7,0,8,10,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233723
  decide +kernel

theorem step152833 : Forces 13 101 11 [1,0,7,0,8,0,10,4,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c890628d1483122082),(2,p 0x318c10840a1082),(1,p 0x63182108)] ?_
  decide +kernel

theorem step152834 : Forces 13 101 11 [1,0,7,0,8,0,0,4,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step89948 : Forces 13 101 10 [1,0,7,0,8,0,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step152829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152830⟩, True.intro⟩, step152831⟩, True.intro⟩, step152832⟩, step152833⟩, True.intro⟩, step152834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43271 : Forces 13 101 9 [1,0,7,0,8,0,0,4,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89948
  decide +kernel

theorem step152835 : Forces 13 101 11 [1,0,7,0,0,8,0,4,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step152836 : Forces 13 101 11 [1,10,7,0,0,8,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step328811 : Forces 13 101 13 [1,0,7,10,0,8,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step328812 : Forces 13 101 13 [1,12,7,10,0,8,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc3462902946),(4445,p 0x739c294a)] ?_
  decide +kernel

theorem step328813 : Forces 13 101 13 [1,0,7,10,12,8,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394460 : Forces 13 101 14 [1,0,7,10,0,8,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step394461 : Forces 13 101 14 [1,13,7,10,0,8,12,4,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step428399 : Forces 13 101 15 [1,0,7,10,13,8,12,4,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step428400 : Forces 13 101 15 [1,14,7,10,13,8,12,4,0,6,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step428401 : Forces 13 101 15 [1,0,7,10,13,8,12,4,14,6,3,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step394462 : Forces 13 101 14 [1,0,7,10,13,8,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step428399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step428400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394463 : Forces 13 101 14 [1,0,7,10,0,8,12,4,13,6,3,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step328814 : Forces 13 101 13 [1,0,7,10,0,8,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394461⟩, True.intro⟩, True.intro⟩, step394462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328815 : Forces 13 101 13 [1,0,7,10,0,8,0,4,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step233724 : Forces 13 101 12 [1,0,7,10,0,8,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328812⟩, True.intro⟩, True.intro⟩, step328813⟩, True.intro⟩, step328814⟩, True.intro⟩, step328815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152837 : Forces 13 101 11 [1,0,7,10,0,8,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233724
  decide +kernel

theorem step328816 : Forces 13 101 13 [1,0,7,0,10,8,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step328817 : Forces 13 101 13 [1,12,7,0,10,8,0,4,0,6,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step328818 : Forces 13 101 13 [1,0,7,12,10,8,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394464 : Forces 13 101 14 [1,0,7,0,10,8,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step394465 : Forces 13 101 14 [1,13,7,0,10,8,12,4,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step394466 : Forces 13 101 14 [1,0,7,13,10,8,12,4,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step394467 : Forces 13 101 14 [1,0,7,0,10,8,12,4,13,6,3,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step328819 : Forces 13 101 13 [1,0,7,0,10,8,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394465⟩, True.intro⟩, step394466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328820 : Forces 13 101 13 [1,0,7,0,10,8,0,4,12,6,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step233725 : Forces 13 101 12 [1,0,7,0,10,8,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328817⟩, True.intro⟩, step328818⟩, True.intro⟩, True.intro⟩, step328819⟩, True.intro⟩, step328820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152838 : Forces 13 101 11 [1,0,7,0,10,8,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233725
  decide +kernel

theorem step152839 : Forces 13 101 11 [1,0,7,0,0,8,10,4,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44d1483122082),(2,p 0xb10840a1082),(1,p 0x162108)] ?_
  decide +kernel

theorem step152840 : Forces 13 101 11 [1,0,7,0,0,8,0,4,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step89949 : Forces 13 101 10 [1,0,7,0,0,8,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step152835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152836⟩, True.intro⟩, step152837⟩, step152838⟩, True.intro⟩, step152839⟩, True.intro⟩, step152840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43272 : Forces 13 101 9 [1,0,7,0,0,8,0,4,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89949
  decide +kernel

theorem step43273 : Forces 13 101 9 [1,0,7,0,0,0,8,4,0,6,3,2] [] Required := by
  refine priced 10000 [(577,p 0x19312818939344f1883162882),(192,p 0x19312818939344f1483122082),(385,p 0x3cb10840a1082),(1731,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step43274 : Forces 13 101 9 [1,0,7,0,0,0,0,4,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step19352 : Forces 13 101 8 [1,0,7,0,0,0,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step43268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43269⟩, True.intro⟩, step43270⟩, step43271⟩, step43272⟩, step43273⟩, True.intro⟩, step43274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43275 : Forces 13 101 9 [1,0,0,7,0,0,0,4,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step43276 : Forces 13 101 9 [1,8,0,7,0,0,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step43277 : Forces 13 101 9 [1,0,8,7,0,0,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282689e314818a3122082),(1667,p 0x44d14a50a1082),(555,p 0x1a294a)] ?_
  decide +kernel

theorem step43278 : Forces 13 101 9 [1,0,0,7,8,0,0,4,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1931282a89062883106962882),(1667,p 0x4a523c631838a1082)] ?_
  decide +kernel

theorem step152841 : Forces 13 101 11 [1,0,0,7,0,8,0,4,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step152842 : Forces 13 101 11 [1,10,0,7,0,8,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step328821 : Forces 13 101 13 [1,0,10,7,0,8,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step328822 : Forces 13 101 13 [1,12,10,7,0,8,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc3462902946),(4445,p 0x739c294a)] ?_
  decide +kernel

theorem step328823 : Forces 13 101 13 [1,0,10,7,12,8,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394468 : Forces 13 101 14 [1,0,10,7,0,8,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step394469 : Forces 13 101 14 [1,13,10,7,0,8,12,4,0,6,3,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step394470 : Forces 13 101 14 [1,0,10,7,13,8,12,4,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step394471 : Forces 13 101 14 [1,0,10,7,0,8,12,4,13,6,3,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step328824 : Forces 13 101 13 [1,0,10,7,0,8,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394469⟩, True.intro⟩, True.intro⟩, step394470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328825 : Forces 13 101 13 [1,0,10,7,0,8,0,4,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step233726 : Forces 13 101 12 [1,0,10,7,0,8,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328822⟩, True.intro⟩, True.intro⟩, step328823⟩, True.intro⟩, step328824⟩, True.intro⟩, step328825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152843 : Forces 13 101 11 [1,0,10,7,0,8,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233726
  decide +kernel

theorem step152844 : Forces 13 101 11 [1,0,0,7,10,8,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98941320e61072873906922082),(555,p 0x64c4a099073083945922082),(1667,p 0x739c38a1082)] ?_
  decide +kernel

theorem step152845 : Forces 13 101 11 [1,0,0,7,0,8,10,4,0,6,3,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4472906922082),(1818,p 0x529438a1082),(455,p 0x38a1082),(454,p 0x18c6)] ?_
  decide +kernel

theorem step152846 : Forces 13 101 11 [1,0,0,7,0,8,0,4,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step89950 : Forces 13 101 10 [1,0,0,7,0,8,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step152841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152842⟩, step152843⟩, True.intro⟩, step152844⟩, True.intro⟩, step152845⟩, True.intro⟩, step152846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43279 : Forces 13 101 9 [1,0,0,7,0,8,0,4,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89950
  decide +kernel

theorem step43280 : Forces 13 101 9 [1,0,0,7,0,0,8,4,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1931281893934482906962882),(193,p 0x3c529438a1082),(576,p 0x34529438a1082),(577,p 0x631838a1082),(577,p 0x38a1082)] ?_
  decide +kernel

theorem step43281 : Forces 13 101 9 [1,0,0,7,0,0,0,4,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step19353 : Forces 13 101 8 [1,0,0,7,0,0,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step43275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43276⟩, step43277⟩, True.intro⟩, step43278⟩, step43279⟩, step43280⟩, True.intro⟩, step43281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43282 : Forces 13 101 9 [1,0,0,0,7,0,0,4,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step43283 : Forces 13 101 9 [1,8,0,0,7,0,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step152847 : Forces 13 101 11 [1,0,8,0,7,0,0,4,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step152848 : Forces 13 101 11 [1,10,8,0,7,0,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step152849 : Forces 13 101 11 [1,0,8,10,7,0,0,4,0,6,3,2] [] Required := by
  refine priced 20 [(2,p 0xc989415448314398818c3162882),(1,p 0x1118c60a1082),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step328826 : Forces 13 101 13 [1,0,8,0,7,10,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step328827 : Forces 13 101 13 [1,12,8,0,7,10,0,4,0,6,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step328828 : Forces 13 101 13 [1,0,8,12,7,10,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394472 : Forces 13 101 14 [1,0,8,0,7,10,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step394473 : Forces 13 101 14 [1,13,8,0,7,10,12,4,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step428402 : Forces 13 101 15 [1,0,8,13,7,10,12,4,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step428403 : Forces 13 101 15 [1,14,8,13,7,10,12,4,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step428404 : Forces 13 101 15 [1,0,8,13,7,10,12,4,14,6,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step394474 : Forces 13 101 14 [1,0,8,13,7,10,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step428402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step428403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394475 : Forces 13 101 14 [1,0,8,0,7,10,12,4,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step328829 : Forces 13 101 13 [1,0,8,0,7,10,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394473⟩, True.intro⟩, step394474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328830 : Forces 13 101 13 [1,0,8,0,7,10,0,4,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step233727 : Forces 13 101 12 [1,0,8,0,7,10,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328827⟩, True.intro⟩, step328828⟩, True.intro⟩, True.intro⟩, step328829⟩, True.intro⟩, step328830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152850 : Forces 13 101 11 [1,0,8,0,7,10,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233727
  decide +kernel

theorem step152851 : Forces 13 101 11 [1,0,8,0,7,0,10,4,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c890628d1483122082),(2,p 0x318c10840a1082),(1,p 0x63182108)] ?_
  decide +kernel

theorem step152852 : Forces 13 101 11 [1,0,8,0,7,0,0,4,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step89951 : Forces 13 101 10 [1,0,8,0,7,0,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step152847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152848⟩, True.intro⟩, step152849⟩, True.intro⟩, step152850⟩, step152851⟩, True.intro⟩, step152852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43284 : Forces 13 101 9 [1,0,8,0,7,0,0,4,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89951
  decide +kernel

theorem step43285 : Forces 13 101 9 [1,0,0,8,7,0,0,4,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1931282a89062883106962882),(1667,p 0x4a523c631838a1082)] ?_
  decide +kernel

theorem step43286 : Forces 13 101 9 [1,0,0,0,7,8,0,4,0,6,3,2] [] Required := by
  refine priced 9998 [(882,p 0x1931282641cc20e51a6922082),(294,p 0x192d282241cc20e51a48e1882),(295,p 0x20e71238a1082),(1470,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step43287 : Forces 13 101 9 [1,0,0,0,7,0,8,4,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0x19312818939320c5226962882),(769,p 0x1cc61238a1082),(1154,p 0x38a1082)] ?_
  decide +kernel

theorem step43288 : Forces 13 101 9 [1,0,0,0,7,0,0,4,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step19354 : Forces 13 101 8 [1,0,0,0,7,0,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step43282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43283⟩, step43284⟩, step43285⟩, True.intro⟩, step43286⟩, step43287⟩, True.intro⟩, step43288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43289 : Forces 13 101 9 [1,0,0,0,0,7,0,4,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step43290 : Forces 13 101 9 [1,8,0,0,0,7,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step152853 : Forces 13 101 11 [1,0,8,0,0,7,0,4,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step152854 : Forces 13 101 11 [1,10,8,0,0,7,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step328831 : Forces 13 101 13 [1,0,8,10,0,7,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step328832 : Forces 13 101 13 [1,12,8,10,0,7,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc3462902946),(4445,p 0x739c294a)] ?_
  decide +kernel

theorem step328833 : Forces 13 101 13 [1,0,8,10,12,7,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394476 : Forces 13 101 14 [1,0,8,10,0,7,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step443034 : Forces 13 101 16 [1,13,8,10,0,7,12,4,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step443035 : Forces 13 101 16 [1,13,8,10,15,7,12,4,0,6,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step443036 : Forces 13 101 16 [1,13,8,10,0,7,12,4,15,6,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step428405 : Forces 13 101 15 [1,13,8,10,0,7,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step443034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394477 : Forces 13 101 14 [1,13,8,10,0,7,12,4,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step428405
  decide +kernel

theorem step394478 : Forces 13 101 14 [1,0,8,10,13,7,12,4,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step394479 : Forces 13 101 14 [1,0,8,10,0,7,12,4,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step328834 : Forces 13 101 13 [1,0,8,10,0,7,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394477⟩, True.intro⟩, True.intro⟩, step394478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328835 : Forces 13 101 13 [1,0,8,10,0,7,0,4,12,6,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step233728 : Forces 13 101 12 [1,0,8,10,0,7,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328832⟩, True.intro⟩, True.intro⟩, step328833⟩, True.intro⟩, step328834⟩, True.intro⟩, step328835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152855 : Forces 13 101 11 [1,0,8,10,0,7,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233728
  decide +kernel

theorem step328836 : Forces 13 101 13 [1,0,8,0,10,7,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step328837 : Forces 13 101 13 [1,12,8,0,10,7,0,4,0,6,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step328838 : Forces 13 101 13 [1,0,8,12,10,7,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394480 : Forces 13 101 14 [1,0,8,0,10,7,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step443037 : Forces 13 101 16 [1,13,8,0,10,7,12,4,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step443038 : Forces 13 101 16 [1,13,8,15,10,7,12,4,0,6,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step443039 : Forces 13 101 16 [1,13,8,0,10,7,12,4,15,6,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step428406 : Forces 13 101 15 [1,13,8,0,10,7,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step443037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394481 : Forces 13 101 14 [1,13,8,0,10,7,12,4,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step428406
  decide +kernel

theorem step394482 : Forces 13 101 14 [1,0,8,13,10,7,12,4,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step394483 : Forces 13 101 14 [1,0,8,0,10,7,12,4,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step328839 : Forces 13 101 13 [1,0,8,0,10,7,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394481⟩, True.intro⟩, step394482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328840 : Forces 13 101 13 [1,0,8,0,10,7,0,4,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step233729 : Forces 13 101 12 [1,0,8,0,10,7,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328837⟩, True.intro⟩, step328838⟩, True.intro⟩, True.intro⟩, step328839⟩, True.intro⟩, step328840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152856 : Forces 13 101 11 [1,0,8,0,10,7,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233729
  decide +kernel

theorem step152857 : Forces 13 101 11 [1,0,8,0,0,7,10,4,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44d1483122082),(2,p 0xb10840a1082),(1,p 0x162108)] ?_
  decide +kernel

theorem step152858 : Forces 13 101 11 [1,0,8,0,0,7,0,4,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step89952 : Forces 13 101 10 [1,0,8,0,0,7,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step152853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152854⟩, True.intro⟩, step152855⟩, step152856⟩, True.intro⟩, step152857⟩, True.intro⟩, step152858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43291 : Forces 13 101 9 [1,0,8,0,0,7,0,4,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89952
  decide +kernel

theorem step152859 : Forces 13 101 11 [1,0,0,8,0,7,0,4,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step152860 : Forces 13 101 11 [1,10,0,8,0,7,0,4,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step328841 : Forces 13 101 13 [1,0,10,8,0,7,0,4,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step328842 : Forces 13 101 13 [1,12,10,8,0,7,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc3462902946),(4445,p 0x739c294a)] ?_
  decide +kernel

theorem step328843 : Forces 13 101 13 [1,0,10,8,12,7,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e5122082),(1667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step394484 : Forces 13 101 14 [1,0,10,8,0,7,12,4,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step394485 : Forces 13 101 14 [1,13,10,8,0,7,12,4,0,6,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step428407 : Forces 13 101 15 [1,0,10,8,13,7,12,4,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step428408 : Forces 13 101 15 [1,14,10,8,13,7,12,4,0,6,3,2] [] Required := by
  refine collision 1 4 4 7 32 ?_
  decide +kernel

theorem step428409 : Forces 13 101 15 [1,0,10,8,13,7,12,4,14,6,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step394486 : Forces 13 101 14 [1,0,10,8,13,7,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step428407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step428408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394487 : Forces 13 101 14 [1,0,10,8,0,7,12,4,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step328844 : Forces 13 101 13 [1,0,10,8,0,7,12,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step394484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step394485⟩, True.intro⟩, True.intro⟩, step394486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328845 : Forces 13 101 13 [1,0,10,8,0,7,0,4,12,6,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step233730 : Forces 13 101 12 [1,0,10,8,0,7,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step328841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step328842⟩, True.intro⟩, True.intro⟩, step328843⟩, True.intro⟩, step328844⟩, True.intro⟩, step328845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152861 : Forces 13 101 11 [1,0,10,8,0,7,0,4,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step233730
  decide +kernel

theorem step152862 : Forces 13 101 11 [1,0,0,8,10,7,0,4,0,6,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98941320e61072873906922082),(555,p 0x64c4a099073083945922082),(1667,p 0x739c38a1082)] ?_
  decide +kernel

theorem step152863 : Forces 13 101 11 [1,0,0,8,0,7,10,4,0,6,3,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4472906922082),(1818,p 0x529438a1082),(455,p 0x38a1082),(454,p 0x18c6)] ?_
  decide +kernel

theorem step152864 : Forces 13 101 11 [1,0,0,8,0,7,0,4,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step89953 : Forces 13 101 10 [1,0,0,8,0,7,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step152859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152860⟩, step152861⟩, True.intro⟩, step152862⟩, True.intro⟩, step152863⟩, True.intro⟩, step152864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43292 : Forces 13 101 9 [1,0,0,8,0,7,0,4,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step89953
  decide +kernel

theorem step43293 : Forces 13 101 9 [1,0,0,0,8,7,0,4,0,6,3,2] [] Required := by
  refine priced 9998 [(882,p 0x1931282641cc20e51a6922082),(294,p 0x192d282241cc20e51a48e1882),(295,p 0x20e71238a1082),(1470,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step43294 : Forces 13 101 9 [1,0,0,0,0,7,8,4,0,6,3,2] [] Required := by
  refine priced 10003 [(455,p 0x19312818938b4988a26962882),(227,p 0x19312818938a4988a25922082),(2500,p 0x59238a1082)] ?_
  decide +kernel

theorem step43295 : Forces 13 101 9 [1,0,0,0,0,7,0,4,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step19355 : Forces 13 101 8 [1,0,0,0,0,7,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step43289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43290⟩, step43291⟩, step43292⟩, step43293⟩, True.intro⟩, step43294⟩, True.intro⟩, step43295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19356 : Forces 13 101 8 [1,0,0,0,0,0,7,4,0,6,3,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step19357 : Forces 13 101 8 [1,0,0,0,0,0,0,4,7,6,3,2] [] Required := by
  refine collision 7 9 9 12 11 ?_
  decide +kernel

theorem step8803 : Forces 13 101 7 [1,0,0,0,0,0,0,4,0,6,3,2] [] Required := by
  refine splitGap ?_ step19350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19351⟩, step19352⟩, step19353⟩, step19354⟩, step19355⟩, step19356⟩, True.intro⟩, step19357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8804 : Forces 13 101 7 [1,0,0,0,0,0,0,0,4,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x193149329a689e5962882),(1,p 0x193149269a279a4922082),(1,p 0x314a2689e69638e1882)] ?_
  decide +kernel

theorem step43296 : Forces 13 101 9 [1,6,0,0,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

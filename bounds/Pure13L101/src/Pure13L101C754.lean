import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31472 : Forces 13 101 9 [1,0,0,0,0,6,7,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step122062 : Forces 13 101 11 [1,8,0,0,0,6,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step122063 : Forces 13 101 11 [1,8,10,0,0,6,7,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c6962106)] ?_
  decide +kernel

theorem step283680 : Forces 13 101 13 [1,8,0,10,0,6,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step283681 : Forces 13 101 13 [1,8,12,10,0,6,7,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step283682 : Forces 13 101 13 [1,8,0,10,12,6,7,4,0,0,2,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844618830c2),(972,p 0xca64a5024318818c2),(278,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step283683 : Forces 13 101 13 [1,8,0,10,0,6,7,4,12,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e31462641483c618830c2),(435,p 0x3262922d4822394824418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step283684 : Forces 13 101 13 [1,8,0,10,0,6,7,4,0,12,2,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step194893 : Forces 13 101 12 [1,8,0,10,0,6,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283681⟩, True.intro⟩, step283682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283683⟩, step283684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122064 : Forces 13 101 11 [1,8,0,10,0,6,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194893
  decide +kernel

theorem step122065 : Forces 13 101 11 [1,8,0,0,10,6,7,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612929134518828c2),(1,p 0x653252812938d24318818c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step122066 : Forces 13 101 11 [1,8,0,0,0,6,7,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c524629044d2c418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step122067 : Forces 13 101 11 [1,8,0,0,0,6,7,4,0,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x2a4a5034b1c318818c2),(1,p 0x264a5034b1c318818c2),(1,p 0x4c94a069218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step66659 : Forces 13 101 10 [1,8,0,0,0,6,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step122062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122063⟩, step122064⟩, step122065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122066⟩, step122067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31473 : Forces 13 101 9 [1,8,0,0,0,6,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66659
  decide +kernel

theorem step31474 : Forces 13 101 9 [1,0,8,0,0,6,7,4,0,0,2,3] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step66660 : Forces 13 101 10 [1,0,0,8,0,6,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step283685 : Forces 13 101 13 [1,9,0,8,0,6,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step412690 : Forces 13 101 15 [1,9,12,8,0,6,7,4,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step412691 : Forces 13 101 15 [1,9,12,8,14,6,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step436066 : Forces 13 101 16 [1,9,12,8,0,6,7,4,14,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436067 : Forces 13 101 16 [1,9,12,8,15,6,7,4,14,0,2,3] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step436068 : Forces 13 101 16 [1,9,12,8,0,6,7,4,14,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step412692 : Forces 13 101 15 [1,9,12,8,0,6,7,4,14,0,2,3] [] Required := by
  refine splitGap ?_ step436066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412693 : Forces 13 101 15 [1,9,12,8,0,6,7,4,0,14,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step365945 : Forces 13 101 14 [1,9,12,8,0,6,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step412690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412692⟩, step412693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283686 : Forces 13 101 13 [1,9,12,8,0,6,7,4,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365945
  decide +kernel

theorem step283687 : Forces 13 101 13 [1,9,0,8,12,6,7,4,0,0,2,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844618830c2),(972,p 0xca64a5024318818c2),(278,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step283688 : Forces 13 101 13 [1,9,0,8,0,6,7,4,12,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e31462641483c618830c2),(435,p 0x3262922d4822394824418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step283689 : Forces 13 101 13 [1,9,0,8,0,6,7,4,0,12,2,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step194894 : Forces 13 101 12 [1,9,0,8,0,6,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283686⟩, True.intro⟩, step283687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283688⟩, step283689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122068 : Forces 13 101 11 [1,9,0,8,0,6,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194894
  decide +kernel

theorem step66661 : Forces 13 101 10 [1,9,0,8,0,6,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122068
  decide +kernel

theorem step66662 : Forces 13 101 10 [1,0,9,8,0,6,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step66663 : Forces 13 101 10 [1,0,0,8,9,6,7,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step66664 : Forces 13 101 10 [1,0,0,8,0,6,7,4,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step66665 : Forces 13 101 10 [1,0,0,8,0,6,7,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31475 : Forces 13 101 9 [1,0,0,8,0,6,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66661⟩, step66662⟩, True.intro⟩, step66663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66664⟩, step66665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31476 : Forces 13 101 9 [1,0,0,0,8,6,7,4,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31477 : Forces 13 101 9 [1,0,0,0,0,6,7,4,8,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31478 : Forces 13 101 9 [1,0,0,0,0,6,7,4,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14247 : Forces 13 101 8 [1,0,0,0,0,6,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31473⟩, step31474⟩, step31475⟩, step31476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31477⟩, step31478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14248 : Forces 13 101 8 [1,0,0,0,0,6,0,4,7,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x64c52462904c939889a6962882),(833,p 0x64c52462904c939889a5922082),(1111,p 0x739c59238a1082),(278,p 0x59238a1082)] ?_
  decide +kernel

theorem step31479 : Forces 13 101 9 [1,0,0,0,0,6,0,4,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step31480 : Forces 13 101 9 [1,8,0,0,0,6,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step122069 : Forces 13 101 11 [1,0,8,0,0,6,0,4,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step122070 : Forces 13 101 11 [1,10,8,0,0,6,0,4,0,7,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98941320e62268a41842082102),(2,p 0x1ce7162108)] ?_
  decide +kernel

theorem step194895 : Forces 13 101 12 [1,0,8,10,0,6,0,4,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194896 : Forces 13 101 12 [1,11,8,10,0,6,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step194897 : Forces 13 101 12 [1,0,8,10,11,6,0,4,0,7,2,3] [] Required := by
  refine priced 16 [(1,p 0x3262504c839841ca1ce4122082),(1,p 0x192d282241cc20e5122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step194898 : Forces 13 101 12 [1,0,8,10,0,6,11,4,0,7,2,3] [] Required := by
  refine priced 9998 [(833,p 0x326250252722314818a3122082),(834,p 0x992940d14a40e1882),(416,p 0x264a5018a50e1882)] ?_
  decide +kernel

theorem step194899 : Forces 13 101 12 [1,0,8,10,0,6,0,4,11,7,2,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step122071 : Forces 13 101 11 [1,0,8,10,0,6,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step194895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194896⟩, True.intro⟩, True.intro⟩, step194897⟩, True.intro⟩, step194898⟩, True.intro⟩, step194899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194900 : Forces 13 101 12 [1,0,8,0,10,6,0,4,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step194901 : Forces 13 101 12 [1,11,8,0,10,6,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step194902 : Forces 13 101 12 [1,0,8,11,10,6,0,4,0,7,2,3] [] Required := by
  refine priced 16 [(1,p 0x3262504c839841ca1ce4122082),(1,p 0x192d282241cc20e5122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step194903 : Forces 13 101 12 [1,0,8,0,10,6,11,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19312812938d1883122082),(555,p 0x19312812938d1483122082),(1667,p 0x10840a1082)] ?_
  decide +kernel

theorem step194904 : Forces 13 101 12 [1,0,8,0,10,6,0,4,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step122072 : Forces 13 101 11 [1,0,8,0,10,6,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step194900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194901⟩, True.intro⟩, step194902⟩, True.intro⟩, True.intro⟩, step194903⟩, True.intro⟩, step194904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122073 : Forces 13 101 11 [1,0,8,0,0,6,10,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0x64c4a04a4e44d1883122082),(555,p 0x64c4a04a4e44d1483122082),(1667,p 0xb10840a1082)] ?_
  decide +kernel

theorem step122074 : Forces 13 101 11 [1,0,8,0,0,6,0,4,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step66666 : Forces 13 101 10 [1,0,8,0,0,6,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step122069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122070⟩, True.intro⟩, step122071⟩, step122072⟩, True.intro⟩, step122073⟩, True.intro⟩, step122074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31481 : Forces 13 101 9 [1,0,8,0,0,6,0,4,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66666
  decide +kernel

theorem step122075 : Forces 13 101 11 [1,0,0,8,0,6,0,4,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step122076 : Forces 13 101 11 [1,10,0,8,0,6,0,4,0,7,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98941320e61e31482c418820c2),(2,p 0xe738529418c6),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step194905 : Forces 13 101 12 [1,0,10,8,0,6,0,4,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194906 : Forces 13 101 12 [1,11,10,8,0,6,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step194907 : Forces 13 101 12 [1,0,10,8,11,6,0,4,0,7,2,3] [] Required := by
  refine priced 16 [(1,p 0x3262504c839841ca1ce4122082),(1,p 0x192d282241cc20e5122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step194908 : Forces 13 101 12 [1,0,10,8,0,6,11,4,0,7,2,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a0524e252622394818a3122082),(1,p 0x326250252722314814a3122082),(4,p 0x14a50a1082)] ?_
  decide +kernel

theorem step194909 : Forces 13 101 12 [1,0,10,8,0,6,0,4,11,7,2,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step122077 : Forces 13 101 11 [1,0,10,8,0,6,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step194905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194906⟩, True.intro⟩, True.intro⟩, step194907⟩, True.intro⟩, step194908⟩, True.intro⟩, step194909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122078 : Forces 13 101 11 [1,0,0,8,10,6,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e61072873906922082),(1111,p 0x739c38a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step122079 : Forces 13 101 11 [1,0,0,8,0,6,10,4,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98940949c4a4c4472906922082),(1,p 0x529438a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step122080 : Forces 13 101 11 [1,0,0,8,0,6,0,4,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step66667 : Forces 13 101 10 [1,0,0,8,0,6,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step122075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122076⟩, step122077⟩, True.intro⟩, step122078⟩, True.intro⟩, step122079⟩, True.intro⟩, step122080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31482 : Forces 13 101 9 [1,0,0,8,0,6,0,4,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66667
  decide +kernel

theorem step31483 : Forces 13 101 9 [1,0,0,0,8,6,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e51a5922082),(556,p 0x20e71638a1082),(1111,p 0x1ce71238a1082),(555,p 0x18c6)] ?_
  decide +kernel

theorem step31484 : Forces 13 101 9 [1,0,0,0,0,6,8,4,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31485 : Forces 13 101 9 [1,0,0,0,0,6,0,4,8,7,2,3] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step14249 : Forces 13 101 8 [1,0,0,0,0,6,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step31479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31480⟩, step31481⟩, step31482⟩, step31483⟩, True.intro⟩, step31484⟩, True.intro⟩, step31485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14250 : Forces 13 101 8 [1,0,0,0,0,0,6,4,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

end Pure13L101

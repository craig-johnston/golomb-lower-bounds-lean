import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39303 : Forces 13 101 9 [1,6,0,0,4,0,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step82048 : Forces 13 101 10 [1,6,8,0,4,0,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82049 : Forces 13 101 10 [1,6,8,9,4,0,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step142854 : Forces 13 101 11 [1,6,8,0,4,9,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142855 : Forces 13 101 11 [1,6,8,10,4,9,0,3,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142856 : Forces 13 101 11 [1,6,8,0,4,9,10,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step142857 : Forces 13 101 11 [1,6,8,0,4,9,0,3,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step142858 : Forces 13 101 11 [1,6,8,0,4,9,0,3,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step82050 : Forces 13 101 10 [1,6,8,0,4,9,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142855⟩, True.intro⟩, True.intro⟩, step142856⟩, True.intro⟩, step142857⟩, True.intro⟩, step142858⟩, True.intro⟩
  decide +kernel

theorem step142859 : Forces 13 101 11 [1,6,8,0,4,0,9,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142860 : Forces 13 101 11 [1,6,8,10,4,0,9,3,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142861 : Forces 13 101 11 [1,6,8,0,4,10,9,3,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step142862 : Forces 13 101 11 [1,6,8,0,4,0,9,3,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step142863 : Forces 13 101 11 [1,6,8,0,4,0,9,3,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82051 : Forces 13 101 10 [1,6,8,0,4,0,9,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142860⟩, True.intro⟩, step142861⟩, True.intro⟩, True.intro⟩, step142862⟩, True.intro⟩, step142863⟩, True.intro⟩
  decide +kernel

theorem step82052 : Forces 13 101 10 [1,6,8,0,4,0,0,3,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step82053 : Forces 13 101 10 [1,6,8,0,4,0,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step39304 : Forces 13 101 9 [1,6,8,0,4,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82049⟩, True.intro⟩, step82050⟩, step82051⟩, True.intro⟩, step82052⟩, True.intro⟩, step82053⟩, True.intro⟩
  decide +kernel

theorem step39305 : Forces 13 101 9 [1,6,0,8,4,0,0,3,0,5,0,2] [] Required := by
  refine priced 61 [(2,p 0x64c5a8c9894154c8314418834618830c2),(1,p 0x64c5a8c989415448314418834518828c2),(2,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x64c5a8c96941544831439882c518828c2),(1,p 0x316b22318c)] ?_
  decide +kernel

theorem step82054 : Forces 13 101 10 [1,6,0,0,4,8,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142864 : Forces 13 101 11 [1,6,9,0,4,8,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142865 : Forces 13 101 11 [1,6,9,10,4,8,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142866 : Forces 13 101 11 [1,6,9,0,4,8,10,3,0,5,0,2] [] Required := by
  refine priced 9992 [(265,p 0x19316a326250312718930a49499041882084102),(177,p 0x19316a326250312714930949488c41852082902),(1151,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step142867 : Forces 13 101 11 [1,6,9,0,4,8,0,3,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step142868 : Forces 13 101 11 [1,6,9,0,4,8,0,3,0,5,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step82055 : Forces 13 101 10 [1,6,9,0,4,8,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142865⟩, True.intro⟩, True.intro⟩, step142866⟩, True.intro⟩, step142867⟩, True.intro⟩, step142868⟩, True.intro⟩
  decide +kernel

theorem step82056 : Forces 13 101 10 [1,6,0,9,4,8,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82057 : Forces 13 101 10 [1,6,0,0,4,8,9,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82058 : Forces 13 101 10 [1,6,0,0,4,8,0,3,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step142869 : Forces 13 101 11 [1,6,0,0,4,8,0,3,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142870 : Forces 13 101 11 [1,6,10,0,4,8,0,3,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step142871 : Forces 13 101 11 [1,6,0,10,4,8,0,3,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step142872 : Forces 13 101 11 [1,6,0,0,4,8,10,3,0,5,9,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94940d1c318818c2),(1666,p 0x992940b1c318818c2),(834,p 0x2908)] ?_
  decide +kernel

theorem step142873 : Forces 13 101 11 [1,6,0,0,4,8,0,3,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step82059 : Forces 13 101 10 [1,6,0,0,4,8,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step142869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142870⟩, step142871⟩, True.intro⟩, True.intro⟩, step142872⟩, True.intro⟩, step142873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39306 : Forces 13 101 9 [1,6,0,0,4,8,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82055⟩, step82056⟩, True.intro⟩, True.intro⟩, step82057⟩, True.intro⟩, step82058⟩, True.intro⟩, step82059⟩, True.intro⟩
  decide +kernel

theorem step82060 : Forces 13 101 10 [1,6,0,0,4,0,8,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step142874 : Forces 13 101 11 [1,6,9,0,4,0,8,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142875 : Forces 13 101 11 [1,6,9,10,4,0,8,3,0,5,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a5250252722398a)] ?_
  decide +kernel

theorem step142876 : Forces 13 101 11 [1,6,9,0,4,10,8,3,0,5,0,2] [] Required := by
  refine priced 9992 [(265,p 0x19316a326250312718930a49499041882084102),(177,p 0x19316a326250312714930949488c41852082902),(1151,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step142877 : Forces 13 101 11 [1,6,9,0,4,0,8,3,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step142878 : Forces 13 101 11 [1,6,9,0,4,0,8,3,0,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step82061 : Forces 13 101 10 [1,6,9,0,4,0,8,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142875⟩, True.intro⟩, step142876⟩, True.intro⟩, True.intro⟩, step142877⟩, True.intro⟩, step142878⟩, True.intro⟩
  decide +kernel

theorem step82062 : Forces 13 101 10 [1,6,0,9,4,0,8,3,0,5,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step82063 : Forces 13 101 10 [1,6,0,0,4,9,8,3,0,5,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82064 : Forces 13 101 10 [1,6,0,0,4,0,8,3,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step82065 : Forces 13 101 10 [1,6,0,0,4,0,8,3,0,5,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39307 : Forces 13 101 9 [1,6,0,0,4,0,8,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82061⟩, step82062⟩, True.intro⟩, step82063⟩, True.intro⟩, True.intro⟩, step82064⟩, True.intro⟩, step82065⟩, True.intro⟩
  decide +kernel

theorem step39308 : Forces 13 101 9 [1,6,0,0,4,0,0,3,8,5,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step82066 : Forces 13 101 10 [1,6,0,0,4,0,0,3,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step82067 : Forces 13 101 10 [1,6,9,0,4,0,0,3,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step82068 : Forces 13 101 10 [1,6,0,9,4,0,0,3,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step82069 : Forces 13 101 10 [1,6,0,0,4,9,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step220895 : Forces 13 101 12 [1,6,0,0,4,0,9,3,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step422400 : Forces 13 101 15 [1,6,11,0,4,0,9,3,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422401 : Forces 13 101 15 [1,6,11,14,4,0,9,3,0,5,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422402 : Forces 13 101 15 [1,6,11,0,4,14,9,3,0,5,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422403 : Forces 13 101 15 [1,6,11,0,4,0,9,3,14,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step384692 : Forces 13 101 14 [1,6,11,0,4,0,9,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step422400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422401⟩, True.intro⟩, step422402⟩, True.intro⟩, True.intro⟩, step422403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314190 : Forces 13 101 13 [1,6,11,0,4,0,9,3,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step384692
  decide +kernel

theorem step220896 : Forces 13 101 12 [1,6,11,0,4,0,9,3,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step314190
  decide +kernel

theorem step220897 : Forces 13 101 12 [1,6,0,11,4,0,9,3,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step220898 : Forces 13 101 12 [1,6,0,0,4,11,9,3,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step220899 : Forces 13 101 12 [1,6,0,0,4,0,9,3,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142879 : Forces 13 101 11 [1,6,0,0,4,0,9,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step220895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220896⟩, step220897⟩, True.intro⟩, step220898⟩, True.intro⟩, True.intro⟩, step220899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82070 : Forces 13 101 10 [1,6,0,0,4,0,9,3,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step142879
  decide +kernel

theorem step82071 : Forces 13 101 10 [1,6,0,0,4,0,0,3,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step39309 : Forces 13 101 9 [1,6,0,0,4,0,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step82066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82067⟩, step82068⟩, True.intro⟩, step82069⟩, step82070⟩, True.intro⟩, step82071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17681 : Forces 13 101 8 [1,6,0,0,4,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39304⟩, step39305⟩, True.intro⟩, step39306⟩, step39307⟩, True.intro⟩, step39308⟩, True.intro⟩, step39309⟩, True.intro⟩
  decide +kernel

theorem step8196 : Forces 13 101 7 [1,6,0,0,4,0,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17681
  decide +kernel

theorem step17682 : Forces 13 101 8 [1,0,6,0,4,0,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82072 : Forces 13 101 10 [1,7,6,0,4,0,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82073 : Forces 13 101 10 [1,7,6,9,4,0,0,3,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step82074 : Forces 13 101 10 [1,7,6,0,4,9,0,3,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step142880 : Forces 13 101 11 [1,7,6,0,4,0,9,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142881 : Forces 13 101 11 [1,7,6,10,4,0,9,3,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step142882 : Forces 13 101 11 [1,7,6,0,4,10,9,3,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step142883 : Forces 13 101 11 [1,7,6,0,4,0,9,3,10,5,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step142884 : Forces 13 101 11 [1,7,6,0,4,0,9,3,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82075 : Forces 13 101 10 [1,7,6,0,4,0,9,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142881⟩, True.intro⟩, step142882⟩, True.intro⟩, True.intro⟩, step142883⟩, True.intro⟩, step142884⟩, True.intro⟩
  decide +kernel

theorem step82076 : Forces 13 101 10 [1,7,6,0,4,0,0,3,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step82077 : Forces 13 101 10 [1,7,6,0,4,0,0,3,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step39310 : Forces 13 101 9 [1,7,6,0,4,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82073⟩, True.intro⟩, step82074⟩, step82075⟩, True.intro⟩, step82076⟩, True.intro⟩, step82077⟩, True.intro⟩
  decide +kernel

theorem step17683 : Forces 13 101 8 [1,7,6,0,4,0,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39310
  decide +kernel

theorem step17684 : Forces 13 101 8 [1,0,6,7,4,0,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step39311 : Forces 13 101 9 [1,0,6,0,4,7,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step142885 : Forces 13 101 11 [1,8,6,0,4,7,0,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142886 : Forces 13 101 11 [1,8,6,10,4,7,0,3,0,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142887 : Forces 13 101 11 [1,8,6,0,4,7,10,3,0,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142888 : Forces 13 101 11 [1,8,6,0,4,7,0,3,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step142889 : Forces 13 101 11 [1,8,6,0,4,7,0,3,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step82078 : Forces 13 101 10 [1,8,6,0,4,7,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142886⟩, True.intro⟩, True.intro⟩, step142887⟩, True.intro⟩, step142888⟩, True.intro⟩, step142889⟩, True.intro⟩
  decide +kernel

theorem step39312 : Forces 13 101 9 [1,8,6,0,4,7,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step82078
  decide +kernel

theorem step39313 : Forces 13 101 9 [1,0,6,8,4,7,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39314 : Forces 13 101 9 [1,0,6,0,4,7,8,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39315 : Forces 13 101 9 [1,0,6,0,4,7,0,3,8,5,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82079 : Forces 13 101 10 [1,0,6,0,4,7,0,3,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step82080 : Forces 13 101 10 [1,9,6,0,4,7,0,3,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step82081 : Forces 13 101 10 [1,0,6,9,4,7,0,3,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step82082 : Forces 13 101 10 [1,0,6,0,4,7,9,3,0,5,8,2] [] Required := by
  refine priced 10000 [(172,p 0x326250312714931120831a3082),(345,p 0x32625031271493111c83162882),(1380,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step82083 : Forces 13 101 10 [1,0,6,0,4,7,0,3,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step39316 : Forces 13 101 9 [1,0,6,0,4,7,0,3,0,5,8,2] [] Required := by
  refine splitGap ?_ step82079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82080⟩, True.intro⟩, step82081⟩, True.intro⟩, True.intro⟩, step82082⟩, True.intro⟩, step82083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17685 : Forces 13 101 8 [1,0,6,0,4,7,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39312⟩, True.intro⟩, step39313⟩, True.intro⟩, True.intro⟩, step39314⟩, True.intro⟩, step39315⟩, True.intro⟩, step39316⟩, True.intro⟩
  decide +kernel

theorem step39317 : Forces 13 101 9 [1,0,6,0,4,0,7,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39318 : Forces 13 101 9 [1,8,6,0,4,0,7,3,0,5,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d464c4a0524e44831468a41852082902),(2,p 0x3262d454a4a04a4e44831458a41842082102),(1,p 0xc98b515292812939120c5162906),(5,p 0x5ad6)] ?_
  decide +kernel

theorem step39319 : Forces 13 101 9 [1,0,6,8,4,0,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39320 : Forces 13 101 9 [1,0,6,0,4,8,7,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39321 : Forces 13 101 9 [1,0,6,0,4,0,7,3,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39322 : Forces 13 101 9 [1,0,6,0,4,0,7,3,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17686 : Forces 13 101 8 [1,0,6,0,4,0,7,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39318⟩, True.intro⟩, step39319⟩, True.intro⟩, step39320⟩, True.intro⟩, True.intro⟩, step39321⟩, True.intro⟩, step39322⟩, True.intro⟩
  decide +kernel

theorem step17687 : Forces 13 101 8 [1,0,6,0,4,0,0,3,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step39323 : Forces 13 101 9 [1,0,6,0,4,0,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step39324 : Forces 13 101 9 [1,8,6,0,4,0,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39325 : Forces 13 101 9 [1,0,6,8,4,0,0,3,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step39326 : Forces 13 101 9 [1,0,6,0,4,8,0,3,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step142890 : Forces 13 101 11 [1,0,6,0,4,0,8,3,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step142891 : Forces 13 101 11 [1,10,6,0,4,0,8,3,0,5,7,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step142892 : Forces 13 101 11 [1,0,6,10,4,0,8,3,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step142893 : Forces 13 101 11 [1,0,6,0,4,10,8,3,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step142894 : Forces 13 101 11 [1,0,6,0,4,0,8,3,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step82084 : Forces 13 101 10 [1,0,6,0,4,0,8,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step142890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step142891⟩, True.intro⟩, step142892⟩, True.intro⟩, step142893⟩, True.intro⟩, True.intro⟩, step142894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39327 : Forces 13 101 9 [1,0,6,0,4,0,8,3,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step82084
  decide +kernel

theorem step39328 : Forces 13 101 9 [1,0,6,0,4,0,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step17688 : Forces 13 101 8 [1,0,6,0,4,0,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39324⟩, True.intro⟩, step39325⟩, True.intro⟩, step39326⟩, step39327⟩, True.intro⟩, step39328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8197 : Forces 13 101 7 [1,0,6,0,4,0,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17683⟩, True.intro⟩, step17684⟩, True.intro⟩, step17685⟩, step17686⟩, True.intro⟩, step17687⟩, True.intro⟩, step17688⟩, True.intro⟩
  decide +kernel

theorem step8198 : Forces 13 101 7 [1,0,0,6,4,0,0,3,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step17689 : Forces 13 101 8 [1,0,0,0,4,6,0,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step82085 : Forces 13 101 10 [1,7,0,0,4,6,0,3,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220900 : Forces 13 101 12 [1,7,9,0,4,6,0,3,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step220901 : Forces 13 101 12 [1,7,9,11,4,6,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step220902 : Forces 13 101 12 [1,7,9,0,4,6,11,3,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step220903 : Forces 13 101 12 [1,7,9,0,4,6,0,3,11,5,0,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step220904 : Forces 13 101 12 [1,7,9,0,4,6,0,3,0,5,11,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step142895 : Forces 13 101 11 [1,7,9,0,4,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step220900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220901⟩, True.intro⟩, True.intro⟩, step220902⟩, True.intro⟩, step220903⟩, True.intro⟩, step220904⟩, True.intro⟩
  decide +kernel

theorem step82086 : Forces 13 101 10 [1,7,9,0,4,6,0,3,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step142895
  decide +kernel

theorem step82087 : Forces 13 101 10 [1,7,0,9,4,6,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82088 : Forces 13 101 10 [1,7,0,0,4,6,9,3,0,5,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82089 : Forces 13 101 10 [1,7,0,0,4,6,0,3,9,5,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step314191 : Forces 13 101 13 [1,7,0,0,4,6,0,3,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step384693 : Forces 13 101 14 [1,7,12,0,4,6,0,3,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384694 : Forces 13 101 14 [1,7,12,13,4,6,0,3,0,5,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c8)] ?_
  decide +kernel

theorem step384695 : Forces 13 101 14 [1,7,12,0,4,6,13,3,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step384696 : Forces 13 101 14 [1,7,12,0,4,6,0,3,13,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314192 : Forces 13 101 13 [1,7,12,0,4,6,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step384693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384694⟩, True.intro⟩, True.intro⟩, step384695⟩, True.intro⟩, step384696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314193 : Forces 13 101 13 [1,7,0,12,4,6,0,3,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step314194 : Forces 13 101 13 [1,7,0,0,4,6,12,3,0,5,9,2] [] Required := by
  refine priced 10000 [(1667,p 0xa94940d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step314195 : Forces 13 101 13 [1,7,0,0,4,6,0,3,12,5,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e610728d24318818c2),(4285,p 0x1218c6)] ?_
  decide +kernel

theorem step220905 : Forces 13 101 12 [1,7,0,0,4,6,0,3,0,5,9,2] [] Required := by
  refine splitGap ?_ step314191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314192⟩, step314193⟩, True.intro⟩, True.intro⟩, step314194⟩, True.intro⟩, step314195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142896 : Forces 13 101 11 [1,7,0,0,4,6,0,3,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step220905
  decide +kernel

theorem step82090 : Forces 13 101 10 [1,7,0,0,4,6,0,3,0,5,9,2] [] Required := by
  refine advance 4 6 ?_ step142896
  decide +kernel

theorem step39329 : Forces 13 101 9 [1,7,0,0,4,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step82085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82086⟩, step82087⟩, True.intro⟩, True.intro⟩, step82088⟩, True.intro⟩, step82089⟩, True.intro⟩, step82090⟩, True.intro⟩
  decide +kernel

theorem step17690 : Forces 13 101 8 [1,7,0,0,4,6,0,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39329
  decide +kernel

theorem step39330 : Forces 13 101 9 [1,0,7,0,4,6,0,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step39331 : Forces 13 101 9 [1,8,7,0,4,6,0,3,0,5,0,2] [] Required := by
  refine priced 9998 [(595,p 0x3262d464c4a0a94730939488c41862083102),(119,p 0x3262d464c4a0a92730839468c41852082902),(238,p 0x3262d454a4a089073073942908),(3334,p 0x5ad6)] ?_
  decide +kernel

theorem step39332 : Forces 13 101 9 [1,0,7,8,4,6,0,3,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step39333 : Forces 13 101 9 [1,0,7,0,4,6,8,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39334 : Forces 13 101 9 [1,0,7,0,4,6,0,3,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step39335 : Forces 13 101 9 [1,0,7,0,4,6,0,3,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step17691 : Forces 13 101 8 [1,0,7,0,4,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39331⟩, True.intro⟩, step39332⟩, True.intro⟩, True.intro⟩, step39333⟩, True.intro⟩, step39334⟩, True.intro⟩, step39335⟩, True.intro⟩
  decide +kernel

theorem step17692 : Forces 13 101 8 [1,0,0,7,4,6,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step17693 : Forces 13 101 8 [1,0,0,0,4,6,7,3,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step17694 : Forces 13 101 8 [1,0,0,0,4,6,0,3,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 10 ?_
  decide +kernel

theorem step39336 : Forces 13 101 9 [1,0,0,0,4,6,0,3,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step39337 : Forces 13 101 9 [1,8,0,0,4,6,0,3,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39338 : Forces 13 101 9 [1,0,8,0,4,6,0,3,0,5,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98941320e610728d1883122082),(769,p 0xa94941120e610728d14830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step39339 : Forces 13 101 9 [1,0,0,8,4,6,0,3,0,5,7,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step39340 : Forces 13 101 9 [1,0,0,0,4,6,8,3,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step39341 : Forces 13 101 9 [1,0,0,0,4,6,0,3,8,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step17695 : Forces 13 101 8 [1,0,0,0,4,6,0,3,0,5,7,2] [] Required := by
  refine splitGap ?_ step39336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39337⟩, step39338⟩, step39339⟩, True.intro⟩, True.intro⟩, step39340⟩, True.intro⟩, step39341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8199 : Forces 13 101 7 [1,0,0,0,4,6,0,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17690⟩, step17691⟩, step17692⟩, True.intro⟩, True.intro⟩, step17693⟩, True.intro⟩, step17694⟩, True.intro⟩, step17695⟩, True.intro⟩
  decide +kernel

theorem step17696 : Forces 13 101 8 [1,0,0,0,4,0,6,3,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step142897 : Forces 13 101 11 [1,7,0,0,4,0,6,3,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220906 : Forces 13 101 12 [1,7,10,0,4,0,6,3,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220907 : Forces 13 101 12 [1,7,10,11,4,0,6,3,0,5,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220908 : Forces 13 101 12 [1,7,10,0,4,11,6,3,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step220909 : Forces 13 101 12 [1,7,10,0,4,0,6,3,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step220910 : Forces 13 101 12 [1,7,10,0,4,0,6,3,0,5,11,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step142898 : Forces 13 101 11 [1,7,10,0,4,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step220906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220907⟩, True.intro⟩, step220908⟩, True.intro⟩, True.intro⟩, step220909⟩, True.intro⟩, step220910⟩, True.intro⟩
  decide +kernel

theorem step142899 : Forces 13 101 11 [1,7,0,10,4,0,6,3,0,5,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step142900 : Forces 13 101 11 [1,7,0,0,4,10,6,3,0,5,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step142901 : Forces 13 101 11 [1,7,0,0,4,0,6,3,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step220911 : Forces 13 101 12 [1,7,0,0,4,0,6,3,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step384697 : Forces 13 101 14 [1,7,11,0,4,0,6,3,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384698 : Forces 13 101 14 [1,7,11,13,4,0,6,3,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step384699 : Forces 13 101 14 [1,7,11,0,4,13,6,3,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step384700 : Forces 13 101 14 [1,7,11,0,4,0,6,3,13,5,10,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step314196 : Forces 13 101 13 [1,7,11,0,4,0,6,3,0,5,10,2] [] Required := by
  refine splitGap ?_ step384697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384698⟩, True.intro⟩, step384699⟩, True.intro⟩, True.intro⟩, step384700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220912 : Forces 13 101 12 [1,7,11,0,4,0,6,3,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step314196
  decide +kernel

theorem step220913 : Forces 13 101 12 [1,7,0,11,4,0,6,3,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step220914 : Forces 13 101 12 [1,7,0,0,4,11,6,3,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step220915 : Forces 13 101 12 [1,7,0,0,4,0,6,3,11,5,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142902 : Forces 13 101 11 [1,7,0,0,4,0,6,3,0,5,10,2] [] Required := by
  refine splitGap ?_ step220911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220912⟩, step220913⟩, True.intro⟩, step220914⟩, True.intro⟩, True.intro⟩, step220915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82091 : Forces 13 101 10 [1,7,0,0,4,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step142897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142898⟩, step142899⟩, True.intro⟩, step142900⟩, True.intro⟩, True.intro⟩, step142901⟩, True.intro⟩, step142902⟩, True.intro⟩
  decide +kernel

theorem step39342 : Forces 13 101 9 [1,7,0,0,4,0,6,3,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step82091
  decide +kernel

theorem step17697 : Forces 13 101 8 [1,7,0,0,4,0,6,3,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step39342
  decide +kernel

theorem step39343 : Forces 13 101 9 [1,0,7,0,4,0,6,3,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step39344 : Forces 13 101 9 [1,8,7,0,4,0,6,3,0,5,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step39345 : Forces 13 101 9 [1,0,7,8,4,0,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step39346 : Forces 13 101 9 [1,0,7,0,4,8,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step39347 : Forces 13 101 9 [1,0,7,0,4,0,6,3,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step39348 : Forces 13 101 9 [1,0,7,0,4,0,6,3,0,5,8,2] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062911c83162882),(166,p 0xa94940949c890628b14830e1882),(167,p 0x5494a0890628b14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step17698 : Forces 13 101 8 [1,0,7,0,4,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step39343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39344⟩, True.intro⟩, step39345⟩, True.intro⟩, step39346⟩, True.intro⟩, True.intro⟩, step39347⟩, True.intro⟩, step39348⟩, True.intro⟩
  decide +kernel

theorem step17699 : Forces 13 101 8 [1,0,0,7,4,0,6,3,0,5,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17700 : Forces 13 101 8 [1,0,0,0,4,7,6,3,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17701 : Forces 13 101 8 [1,0,0,0,4,0,6,3,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step17702 : Forces 13 101 8 [1,0,0,0,4,0,6,3,0,5,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8200 : Forces 13 101 7 [1,0,0,0,4,0,6,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step17696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17697⟩, step17698⟩, step17699⟩, True.intro⟩, step17700⟩, True.intro⟩, True.intro⟩, step17701⟩, True.intro⟩, step17702⟩, True.intro⟩
  decide +kernel

theorem step8201 : Forces 13 101 7 [1,0,0,0,4,0,0,3,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

end Pure13L101

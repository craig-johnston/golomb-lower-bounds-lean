import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22928 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22929 : Forces 13 101 9 [1,2,8,7,0,0,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step101990 : Forces 13 101 11 [1,2,0,7,8,0,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step101991 : Forces 13 101 11 [1,2,10,7,8,0,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step167827 : Forces 13 101 12 [1,2,0,7,8,10,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167828 : Forces 13 101 12 [1,2,11,7,8,10,0,6,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step255093 : Forces 13 101 13 [1,2,0,7,8,10,11,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255094 : Forces 13 101 13 [1,2,12,7,8,10,11,6,0,0,4,5] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step255095 : Forces 13 101 13 [1,2,0,7,8,10,11,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255096 : Forces 13 101 13 [1,2,0,7,8,10,11,6,0,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167829 : Forces 13 101 12 [1,2,0,7,8,10,11,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255095⟩, step255096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167830 : Forces 13 101 12 [1,2,0,7,8,10,0,6,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step167831 : Forces 13 101 12 [1,2,0,7,8,10,0,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101992 : Forces 13 101 11 [1,2,0,7,8,10,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167829⟩, True.intro⟩, step167830⟩, step167831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167832 : Forces 13 101 12 [1,2,0,7,8,0,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167833 : Forces 13 101 12 [1,2,11,7,8,0,10,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step255097 : Forces 13 101 13 [1,2,0,7,8,11,10,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255098 : Forces 13 101 13 [1,2,12,7,8,11,10,6,0,0,4,5] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step255099 : Forces 13 101 13 [1,2,0,7,8,11,10,6,12,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255100 : Forces 13 101 13 [1,2,0,7,8,11,10,6,0,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167834 : Forces 13 101 12 [1,2,0,7,8,11,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255099⟩, step255100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167835 : Forces 13 101 12 [1,2,0,7,8,0,10,6,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step167836 : Forces 13 101 12 [1,2,0,7,8,0,10,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101993 : Forces 13 101 11 [1,2,0,7,8,0,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167833⟩, True.intro⟩, True.intro⟩, step167834⟩, True.intro⟩, True.intro⟩, step167835⟩, step167836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101994 : Forces 13 101 11 [1,2,0,7,8,0,0,6,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step167837 : Forces 13 101 12 [1,2,0,7,8,0,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step167838 : Forces 13 101 12 [1,2,11,7,8,0,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167839 : Forces 13 101 12 [1,2,0,7,8,11,0,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step255101 : Forces 13 101 13 [1,2,0,7,8,0,11,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255102 : Forces 13 101 13 [1,2,12,7,8,0,11,6,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349925 : Forces 13 101 14 [1,2,0,7,8,12,11,6,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349926 : Forces 13 101 14 [1,2,13,7,8,12,11,6,0,10,4,5] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step349927 : Forces 13 101 14 [1,2,0,7,8,12,11,6,13,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step255103 : Forces 13 101 13 [1,2,0,7,8,12,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step349925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255104 : Forces 13 101 13 [1,2,0,7,8,0,11,6,12,10,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167840 : Forces 13 101 12 [1,2,0,7,8,0,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255102⟩, True.intro⟩, True.intro⟩, step255103⟩, True.intro⟩, True.intro⟩, step255104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167841 : Forces 13 101 12 [1,2,0,7,8,0,0,6,11,10,4,5] [] Required := by
  refine priced 9 [(1,p 0x134c831439882c518828c2)] ?_
  decide +kernel

theorem step101995 : Forces 13 101 11 [1,2,0,7,8,0,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step167837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167838⟩, True.intro⟩, True.intro⟩, step167839⟩, step167840⟩, True.intro⟩, step167841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51330 : Forces 13 101 10 [1,2,0,7,8,0,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step101990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101991⟩, True.intro⟩, True.intro⟩, step101992⟩, step101993⟩, True.intro⟩, step101994⟩, step101995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22930 : Forces 13 101 9 [1,2,0,7,8,0,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51330
  decide +kernel

theorem step101996 : Forces 13 101 11 [1,2,0,7,0,8,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101997 : Forces 13 101 11 [1,2,10,7,0,8,0,6,0,0,4,5] [] Required := by
  refine priced 10000 [(256,p 0x1964c4a0992730f1ca40c51862883142),(770,p 0x32c92941320e61e3148),(1025,p 0x3299294111ce61a2948),(770,p 0x4a52)] ?_
  decide +kernel

theorem step167842 : Forces 13 101 12 [1,2,0,7,10,8,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167843 : Forces 13 101 12 [1,2,11,7,10,8,0,6,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step167844 : Forces 13 101 12 [1,2,0,7,10,8,11,6,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step167845 : Forces 13 101 12 [1,2,0,7,10,8,0,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255105 : Forces 13 101 13 [1,2,0,7,10,8,0,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step255106 : Forces 13 101 13 [1,2,12,7,10,8,0,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255107 : Forces 13 101 13 [1,2,0,7,10,8,12,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step255108 : Forces 13 101 13 [1,2,0,7,10,8,0,6,12,11,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167846 : Forces 13 101 12 [1,2,0,7,10,8,0,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255107⟩, True.intro⟩, step255108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101998 : Forces 13 101 11 [1,2,0,7,10,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167844⟩, True.intro⟩, step167845⟩, step167846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167847 : Forces 13 101 12 [1,2,0,7,0,8,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167848 : Forces 13 101 12 [1,2,11,7,0,8,10,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step167849 : Forces 13 101 12 [1,2,0,7,11,8,10,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255109 : Forces 13 101 13 [1,2,0,7,0,8,10,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255110 : Forces 13 101 13 [1,2,12,7,0,8,10,6,11,0,4,5] [] Required := by
  refine priced 4 [(1,p 0x1929491a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step255111 : Forces 13 101 13 [1,2,0,7,12,8,10,6,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255112 : Forces 13 101 13 [1,2,0,7,0,8,10,6,11,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167850 : Forces 13 101 12 [1,2,0,7,0,8,10,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255110⟩, True.intro⟩, step255111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255113 : Forces 13 101 13 [1,2,0,7,0,8,10,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255114 : Forces 13 101 13 [1,2,12,7,0,8,10,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255115 : Forces 13 101 13 [1,2,0,7,12,8,10,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step255116 : Forces 13 101 13 [1,2,0,7,0,8,10,6,12,11,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step167851 : Forces 13 101 12 [1,2,0,7,0,8,10,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255114⟩, True.intro⟩, step255115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101999 : Forces 13 101 11 [1,2,0,7,0,8,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167848⟩, True.intro⟩, step167849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167850⟩, step167851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167852 : Forces 13 101 12 [1,2,0,7,0,8,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167853 : Forces 13 101 12 [1,2,11,7,0,8,0,6,10,0,4,5] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step255117 : Forces 13 101 13 [1,2,0,7,11,8,0,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255118 : Forces 13 101 13 [1,2,12,7,11,8,0,6,10,0,4,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step255119 : Forces 13 101 13 [1,2,0,7,11,8,12,6,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255120 : Forces 13 101 13 [1,2,0,7,11,8,0,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167854 : Forces 13 101 12 [1,2,0,7,11,8,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255119⟩, True.intro⟩, True.intro⟩, step255120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255121 : Forces 13 101 13 [1,2,0,7,0,8,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255122 : Forces 13 101 13 [1,2,12,7,0,8,11,6,10,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step255123 : Forces 13 101 13 [1,2,0,7,12,8,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255124 : Forces 13 101 13 [1,2,0,7,0,8,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167855 : Forces 13 101 12 [1,2,0,7,0,8,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255122⟩, True.intro⟩, step255123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167856 : Forces 13 101 12 [1,2,0,7,0,8,0,6,10,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102000 : Forces 13 101 11 [1,2,0,7,0,8,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step167852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167853⟩, True.intro⟩, step167854⟩, True.intro⟩, step167855⟩, True.intro⟩, True.intro⟩, step167856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167857 : Forces 13 101 12 [1,2,0,7,0,8,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167858 : Forces 13 101 12 [1,2,11,7,0,8,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167859 : Forces 13 101 12 [1,2,0,7,11,8,0,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step167860 : Forces 13 101 12 [1,2,0,7,0,8,11,6,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step167861 : Forces 13 101 12 [1,2,0,7,0,8,0,6,11,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102001 : Forces 13 101 11 [1,2,0,7,0,8,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step167857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167858⟩, True.intro⟩, step167859⟩, True.intro⟩, step167860⟩, True.intro⟩, step167861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51331 : Forces 13 101 10 [1,2,0,7,0,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step101996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101997⟩, True.intro⟩, step101998⟩, True.intro⟩, step101999⟩, True.intro⟩, step102000⟩, step102001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22931 : Forces 13 101 9 [1,2,0,7,0,8,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51331
  decide +kernel

theorem step102002 : Forces 13 101 11 [1,2,0,7,0,0,8,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102003 : Forces 13 101 11 [1,2,10,7,0,0,8,6,0,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step167862 : Forces 13 101 12 [1,2,0,7,10,0,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167863 : Forces 13 101 12 [1,2,11,7,10,0,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step255125 : Forces 13 101 13 [1,2,0,7,10,11,8,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255126 : Forces 13 101 13 [1,2,12,7,10,11,8,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255127 : Forces 13 101 13 [1,2,0,7,10,11,8,6,12,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255128 : Forces 13 101 13 [1,2,0,7,10,11,8,6,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167864 : Forces 13 101 12 [1,2,0,7,10,11,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255127⟩, step255128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167865 : Forces 13 101 12 [1,2,0,7,10,0,8,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255129 : Forces 13 101 13 [1,2,0,7,10,0,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255130 : Forces 13 101 13 [1,2,12,7,10,0,8,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255131 : Forces 13 101 13 [1,2,0,7,10,12,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step255132 : Forces 13 101 13 [1,2,0,7,10,0,8,6,12,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167866 : Forces 13 101 12 [1,2,0,7,10,0,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255130⟩, True.intro⟩, True.intro⟩, step255131⟩, True.intro⟩, True.intro⟩, step255132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102004 : Forces 13 101 11 [1,2,0,7,10,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167863⟩, True.intro⟩, True.intro⟩, step167864⟩, True.intro⟩, True.intro⟩, step167865⟩, step167866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167867 : Forces 13 101 12 [1,2,0,7,0,10,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167868 : Forces 13 101 12 [1,2,11,7,0,10,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167869 : Forces 13 101 12 [1,2,0,7,11,10,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255133 : Forces 13 101 13 [1,2,0,7,0,10,8,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255134 : Forces 13 101 13 [1,2,12,7,0,10,8,6,11,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349928 : Forces 13 101 14 [1,2,0,7,12,10,8,6,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349929 : Forces 13 101 14 [1,2,13,7,12,10,8,6,11,0,4,5] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step349930 : Forces 13 101 14 [1,2,0,7,12,10,8,6,11,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step255135 : Forces 13 101 13 [1,2,0,7,12,10,8,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step349928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255136 : Forces 13 101 13 [1,2,0,7,0,10,8,6,11,12,4,5] [] Required := by
  refine priced 9996 [(185,p 0x26414834618830c2),(741,p 0x22314824418820c2),(555,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step167870 : Forces 13 101 12 [1,2,0,7,0,10,8,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255134⟩, True.intro⟩, step255135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255137 : Forces 13 101 13 [1,2,0,7,0,10,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255138 : Forces 13 101 13 [1,2,12,7,0,10,8,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349931 : Forces 13 101 14 [1,2,0,7,12,10,8,6,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349932 : Forces 13 101 14 [1,2,13,7,12,10,8,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349933 : Forces 13 101 14 [1,2,0,7,12,10,8,6,13,11,4,5] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step255139 : Forces 13 101 13 [1,2,0,7,12,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step349931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255140 : Forces 13 101 13 [1,2,0,7,0,10,8,6,12,11,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step167871 : Forces 13 101 12 [1,2,0,7,0,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255138⟩, True.intro⟩, step255139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102005 : Forces 13 101 11 [1,2,0,7,0,10,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167868⟩, True.intro⟩, step167869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167870⟩, step167871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167872 : Forces 13 101 12 [1,2,0,7,0,0,8,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167873 : Forces 13 101 12 [1,2,11,7,0,0,8,6,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step255141 : Forces 13 101 13 [1,2,0,7,11,0,8,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255142 : Forces 13 101 13 [1,2,12,7,11,0,8,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step349934 : Forces 13 101 14 [1,2,0,7,11,12,8,6,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349935 : Forces 13 101 14 [1,2,13,7,11,12,8,6,10,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step349936 : Forces 13 101 14 [1,2,0,7,11,12,8,6,10,13,4,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step255143 : Forces 13 101 13 [1,2,0,7,11,12,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step349934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255144 : Forces 13 101 13 [1,2,0,7,11,0,8,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167874 : Forces 13 101 12 [1,2,0,7,11,0,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255142⟩, True.intro⟩, True.intro⟩, step255143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255145 : Forces 13 101 13 [1,2,0,7,0,11,8,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255146 : Forces 13 101 13 [1,2,12,7,0,11,8,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255147 : Forces 13 101 13 [1,2,0,7,12,11,8,6,10,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255148 : Forces 13 101 13 [1,2,0,7,0,11,8,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167875 : Forces 13 101 12 [1,2,0,7,0,11,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255146⟩, True.intro⟩, step255147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167876 : Forces 13 101 12 [1,2,0,7,0,0,8,6,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102006 : Forces 13 101 11 [1,2,0,7,0,0,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step167872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167873⟩, True.intro⟩, step167874⟩, step167875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102007 : Forces 13 101 11 [1,2,0,7,0,0,8,6,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51332 : Forces 13 101 10 [1,2,0,7,0,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102003⟩, True.intro⟩, step102004⟩, step102005⟩, True.intro⟩, True.intro⟩, step102006⟩, step102007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22932 : Forces 13 101 9 [1,2,0,7,0,0,8,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51332
  decide +kernel

theorem step102008 : Forces 13 101 11 [1,2,0,7,0,0,0,6,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step102009 : Forces 13 101 11 [1,2,10,7,0,0,0,6,8,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step102010 : Forces 13 101 11 [1,2,0,7,10,0,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step167877 : Forces 13 101 12 [1,2,0,7,0,10,0,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167878 : Forces 13 101 12 [1,2,11,7,0,10,0,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step167879 : Forces 13 101 12 [1,2,0,7,11,10,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255149 : Forces 13 101 13 [1,2,0,7,0,10,11,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255150 : Forces 13 101 13 [1,2,12,7,0,10,11,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step349937 : Forces 13 101 14 [1,2,0,7,12,10,11,6,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349938 : Forces 13 101 14 [1,2,13,7,12,10,11,6,8,0,4,5] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step349939 : Forces 13 101 14 [1,2,0,7,12,10,11,6,8,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step255151 : Forces 13 101 13 [1,2,0,7,12,10,11,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step349937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255152 : Forces 13 101 13 [1,2,0,7,0,10,11,6,8,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167880 : Forces 13 101 12 [1,2,0,7,0,10,11,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255150⟩, True.intro⟩, step255151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167881 : Forces 13 101 12 [1,2,0,7,0,10,0,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102011 : Forces 13 101 11 [1,2,0,7,0,10,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step167877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167878⟩, True.intro⟩, step167879⟩, True.intro⟩, step167880⟩, True.intro⟩, True.intro⟩, step167881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167882 : Forces 13 101 12 [1,2,0,7,0,0,10,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167883 : Forces 13 101 12 [1,2,11,7,0,0,10,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step167884 : Forces 13 101 12 [1,2,0,7,11,0,10,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step255153 : Forces 13 101 13 [1,2,0,7,0,11,10,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255154 : Forces 13 101 13 [1,2,12,7,0,11,10,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step349940 : Forces 13 101 14 [1,2,0,7,12,11,10,6,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349941 : Forces 13 101 14 [1,2,13,7,12,11,10,6,8,0,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step349942 : Forces 13 101 14 [1,2,0,7,12,11,10,6,8,13,4,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step255155 : Forces 13 101 13 [1,2,0,7,12,11,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step349940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255156 : Forces 13 101 13 [1,2,0,7,0,11,10,6,8,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167885 : Forces 13 101 12 [1,2,0,7,0,11,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255154⟩, True.intro⟩, step255155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167886 : Forces 13 101 12 [1,2,0,7,0,0,10,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102012 : Forces 13 101 11 [1,2,0,7,0,0,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step167882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167883⟩, True.intro⟩, step167884⟩, step167885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102013 : Forces 13 101 11 [1,2,0,7,0,0,0,6,8,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51333 : Forces 13 101 10 [1,2,0,7,0,0,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step102008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102009⟩, True.intro⟩, step102010⟩, step102011⟩, step102012⟩, True.intro⟩, True.intro⟩, step102013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22933 : Forces 13 101 9 [1,2,0,7,0,0,0,6,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51333
  decide +kernel

theorem step102014 : Forces 13 101 11 [1,2,0,7,0,0,0,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step102015 : Forces 13 101 11 [1,2,10,7,0,0,0,6,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step102016 : Forces 13 101 11 [1,2,0,7,10,0,0,6,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step167887 : Forces 13 101 12 [1,2,0,7,0,10,0,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167888 : Forces 13 101 12 [1,2,11,7,0,10,0,6,0,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step349943 : Forces 13 101 14 [1,2,0,7,11,10,0,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349944 : Forces 13 101 14 [1,2,13,7,11,10,0,6,0,8,4,5] [] Required := by
  refine priced 10001 [(769,p 0x325a5044839839ca),(1539,p 0x1525282241cc)] ?_
  decide +kernel

theorem step404351 : Forces 13 101 15 [1,2,0,7,11,10,13,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404352 : Forces 13 101 15 [1,2,14,7,11,10,13,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404353 : Forces 13 101 15 [1,2,0,7,11,10,13,6,14,8,4,5] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step349945 : Forces 13 101 14 [1,2,0,7,11,10,13,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349946 : Forces 13 101 14 [1,2,0,7,11,10,0,6,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step255157 : Forces 13 101 13 [1,2,0,7,11,10,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step349943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349945⟩, True.intro⟩, step349946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167889 : Forces 13 101 12 [1,2,0,7,11,10,0,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255157
  decide +kernel

theorem step167890 : Forces 13 101 12 [1,2,0,7,0,10,11,6,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step167891 : Forces 13 101 12 [1,2,0,7,0,10,0,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step102017 : Forces 13 101 11 [1,2,0,7,0,10,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step167887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167888⟩, True.intro⟩, step167889⟩, True.intro⟩, step167890⟩, True.intro⟩, step167891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167892 : Forces 13 101 12 [1,2,0,7,0,0,10,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step167893 : Forces 13 101 12 [1,2,11,7,0,0,10,6,0,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step349947 : Forces 13 101 14 [1,2,0,7,11,0,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349948 : Forces 13 101 14 [1,2,13,7,11,0,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404354 : Forces 13 101 15 [1,2,0,7,11,13,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404355 : Forces 13 101 15 [1,2,14,7,11,13,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404356 : Forces 13 101 15 [1,2,0,7,11,13,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step349949 : Forces 13 101 14 [1,2,0,7,11,13,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349950 : Forces 13 101 14 [1,2,0,7,11,0,10,6,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step255158 : Forces 13 101 13 [1,2,0,7,11,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step349947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349948⟩, True.intro⟩, True.intro⟩, step349949⟩, True.intro⟩, True.intro⟩, step349950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167894 : Forces 13 101 12 [1,2,0,7,11,0,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255158
  decide +kernel

theorem step349951 : Forces 13 101 14 [1,2,0,7,0,11,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349952 : Forces 13 101 14 [1,2,13,7,0,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404357 : Forces 13 101 15 [1,2,0,7,13,11,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404358 : Forces 13 101 15 [1,2,14,7,13,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404359 : Forces 13 101 15 [1,2,0,7,13,11,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step349953 : Forces 13 101 14 [1,2,0,7,13,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349954 : Forces 13 101 14 [1,2,0,7,0,11,10,6,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step255159 : Forces 13 101 13 [1,2,0,7,0,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step349951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349952⟩, True.intro⟩, step349953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167895 : Forces 13 101 12 [1,2,0,7,0,11,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255159
  decide +kernel

theorem step167896 : Forces 13 101 12 [1,2,0,7,0,0,10,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step102018 : Forces 13 101 11 [1,2,0,7,0,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step167892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167893⟩, True.intro⟩, step167894⟩, step167895⟩, True.intro⟩, True.intro⟩, step167896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102019 : Forces 13 101 11 [1,2,0,7,0,0,0,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step51334 : Forces 13 101 10 [1,2,0,7,0,0,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step102014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102015⟩, True.intro⟩, step102016⟩, step102017⟩, step102018⟩, True.intro⟩, step102019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22934 : Forces 13 101 9 [1,2,0,7,0,0,0,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51334
  decide +kernel

theorem step10655 : Forces 13 101 8 [1,2,0,7,0,0,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step22928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22929⟩, True.intro⟩, step22930⟩, step22931⟩, step22932⟩, True.intro⟩, step22933⟩, step22934⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32079 : Forces 13 101 9 [1,3,7,0,5,0,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step32080 : Forces 13 101 9 [1,3,7,8,5,0,0,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step32081 : Forces 13 101 9 [1,3,7,0,5,8,0,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0xcaa529244739c2108),(714,p 0x19294a2239ce),(714,p 0x64a52839ce)] ?_
  decide +kernel

theorem step68231 : Forces 13 101 10 [1,3,7,0,5,0,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step68232 : Forces 13 101 10 [1,3,7,9,5,0,8,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step68233 : Forces 13 101 10 [1,3,7,0,5,9,8,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478e41862083102),(1429,p 0x1954a5244210),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step68234 : Forces 13 101 10 [1,3,7,0,5,0,8,9,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0xc94a5063182108),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step288361 : Forces 13 101 13 [1,3,7,0,5,0,8,0,6,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step288362 : Forces 13 101 13 [1,3,7,12,5,0,8,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step368133 : Forces 13 101 14 [1,3,7,0,5,12,8,0,6,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step368134 : Forces 13 101 14 [1,3,7,13,5,12,8,0,6,9,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step413720 : Forces 13 101 15 [1,3,7,0,5,12,8,13,6,9,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step413721 : Forces 13 101 15 [1,3,7,14,5,12,8,13,6,9,0,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step413722 : Forces 13 101 15 [1,3,7,0,5,12,8,13,6,9,14,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step368135 : Forces 13 101 14 [1,3,7,0,5,12,8,13,6,9,0,2] [] Required := by
  refine splitGap ?_ step413720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413722⟩, True.intro⟩
  decide +kernel

theorem step368136 : Forces 13 101 14 [1,3,7,0,5,12,8,0,6,9,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step288363 : Forces 13 101 13 [1,3,7,0,5,12,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step368133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368135⟩, True.intro⟩, True.intro⟩, step368136⟩, True.intro⟩
  decide +kernel

theorem step288364 : Forces 13 101 13 [1,3,7,0,5,0,8,12,6,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a45ad04c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step288365 : Forces 13 101 13 [1,3,7,0,5,0,8,0,6,9,12,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44731468a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step198487 : Forces 13 101 12 [1,3,7,0,5,0,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step288361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288362⟩, True.intro⟩, step288363⟩, True.intro⟩, step288364⟩, True.intro⟩, True.intro⟩, step288365⟩, True.intro⟩
  decide +kernel

theorem step124593 : Forces 13 101 11 [1,3,7,0,5,0,8,0,6,9,0,2] [] Required := by
  refine advance 0 3 ?_ step198487
  decide +kernel

theorem step68235 : Forces 13 101 10 [1,3,7,0,5,0,8,0,6,9,0,2] [] Required := by
  refine advance 1 3 ?_ step124593
  decide +kernel

theorem step68236 : Forces 13 101 10 [1,3,7,0,5,0,8,0,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32082 : Forces 13 101 9 [1,3,7,0,5,0,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68232⟩, True.intro⟩, step68233⟩, True.intro⟩, step68234⟩, True.intro⟩, step68235⟩, step68236⟩, True.intro⟩
  decide +kernel

theorem step32083 : Forces 13 101 9 [1,3,7,0,5,0,0,8,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step32084 : Forces 13 101 9 [1,3,7,0,5,0,0,0,6,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step32085 : Forces 13 101 9 [1,3,7,0,5,0,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14420 : Forces 13 101 8 [1,3,7,0,5,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32080⟩, True.intro⟩, step32081⟩, step32082⟩, step32083⟩, True.intro⟩, step32084⟩, step32085⟩, True.intro⟩
  decide +kernel

theorem step32086 : Forces 13 101 9 [1,3,0,7,5,0,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step32087 : Forces 13 101 9 [1,3,8,7,5,0,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step68237 : Forces 13 101 10 [1,3,0,7,5,8,0,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step68238 : Forces 13 101 10 [1,3,9,7,5,8,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68239 : Forces 13 101 10 [1,3,0,7,5,8,9,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step68240 : Forces 13 101 10 [1,3,0,7,5,8,0,9,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step68241 : Forces 13 101 10 [1,3,0,7,5,8,0,0,6,9,0,2] [] Required := by
  refine priced 9998 [(119,p 0x3262d4316932a92730939441c834618830c2),(357,p 0x3262d4316932a92730839439c834618830c2),(476,p 0x3262d431692a990730739439c82c518828c2),(1667,p 0x316b2239ce)] ?_
  decide +kernel

theorem step124594 : Forces 13 101 11 [1,3,0,7,5,8,0,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step124595 : Forces 13 101 11 [1,3,10,7,5,8,0,0,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124596 : Forces 13 101 11 [1,3,0,7,5,8,10,0,6,0,9,2] [] Required := by
  refine priced 9999 [(638,p 0xc98a4992907128309414420834618830c2),(213,p 0x64c524a928389418420a34618828c2),(2128,p 0x5294)] ?_
  decide +kernel

theorem step124597 : Forces 13 101 11 [1,3,0,7,5,8,0,10,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step413723 : Forces 13 101 15 [1,3,0,7,5,8,0,0,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step413724 : Forces 13 101 15 [1,3,14,7,5,8,0,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step413725 : Forces 13 101 15 [1,3,0,7,5,8,14,0,6,10,9,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step413726 : Forces 13 101 15 [1,3,0,7,5,8,0,14,6,10,9,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step368137 : Forces 13 101 14 [1,3,0,7,5,8,0,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step413723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413725⟩, step413726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288366 : Forces 13 101 13 [1,3,0,7,5,8,0,0,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step368137
  decide +kernel

theorem step198488 : Forces 13 101 12 [1,3,0,7,5,8,0,0,6,10,9,2] [] Required := by
  refine advance 3 5 ?_ step288366
  decide +kernel

theorem step124598 : Forces 13 101 11 [1,3,0,7,5,8,0,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198488
  decide +kernel

theorem step68242 : Forces 13 101 10 [1,3,0,7,5,8,0,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step124594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124596⟩, step124597⟩, True.intro⟩, step124598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32088 : Forces 13 101 9 [1,3,0,7,5,8,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68239⟩, step68240⟩, True.intro⟩, step68241⟩, step68242⟩, True.intro⟩
  decide +kernel

theorem step68243 : Forces 13 101 10 [1,3,0,7,5,0,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68244 : Forces 13 101 10 [1,3,9,7,5,0,8,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step68245 : Forces 13 101 10 [1,3,0,7,5,9,8,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step68246 : Forces 13 101 10 [1,3,0,7,5,0,8,9,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step124599 : Forces 13 101 11 [1,3,0,7,5,0,8,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124600 : Forces 13 101 11 [1,3,10,7,5,0,8,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124601 : Forces 13 101 11 [1,3,0,7,5,10,8,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124602 : Forces 13 101 11 [1,3,0,7,5,0,8,10,6,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124603 : Forces 13 101 11 [1,3,0,7,5,0,8,0,6,9,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68247 : Forces 13 101 10 [1,3,0,7,5,0,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step124599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124600⟩, True.intro⟩, True.intro⟩, step124601⟩, True.intro⟩, step124602⟩, True.intro⟩, True.intro⟩, step124603⟩, True.intro⟩
  decide +kernel

theorem step124604 : Forces 13 101 11 [1,3,0,7,5,0,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124605 : Forces 13 101 11 [1,3,10,7,5,0,8,0,6,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step368138 : Forces 13 101 14 [1,3,0,7,5,10,8,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368139 : Forces 13 101 14 [1,3,13,7,5,10,8,0,6,0,9,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step368140 : Forces 13 101 14 [1,3,0,7,5,10,8,13,6,0,9,2] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step368141 : Forces 13 101 14 [1,3,0,7,5,10,8,0,6,13,9,2] [] Required := by
  refine collision 3 6 9 11 22 ?_
  decide +kernel

theorem step288367 : Forces 13 101 13 [1,3,0,7,5,10,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step368138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368140⟩, True.intro⟩, step368141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198489 : Forces 13 101 12 [1,3,0,7,5,10,8,0,6,0,9,2] [] Required := by
  refine advance 3 5 ?_ step288367
  decide +kernel

theorem step124606 : Forces 13 101 11 [1,3,0,7,5,10,8,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198489
  decide +kernel

theorem step124607 : Forces 13 101 11 [1,3,0,7,5,0,8,10,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step368142 : Forces 13 101 14 [1,3,0,7,5,0,8,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368143 : Forces 13 101 14 [1,3,13,7,5,0,8,0,6,10,9,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step368144 : Forces 13 101 14 [1,3,0,7,5,13,8,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step368145 : Forces 13 101 14 [1,3,0,7,5,0,8,13,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288368 : Forces 13 101 13 [1,3,0,7,5,0,8,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step368142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368143⟩, True.intro⟩, True.intro⟩, step368144⟩, True.intro⟩, step368145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198490 : Forces 13 101 12 [1,3,0,7,5,0,8,0,6,10,9,2] [] Required := by
  refine advance 3 5 ?_ step288368
  decide +kernel

theorem step124608 : Forces 13 101 11 [1,3,0,7,5,0,8,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198490
  decide +kernel

theorem step68248 : Forces 13 101 10 [1,3,0,7,5,0,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step124604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124605⟩, True.intro⟩, True.intro⟩, step124606⟩, True.intro⟩, step124607⟩, True.intro⟩, step124608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32089 : Forces 13 101 9 [1,3,0,7,5,0,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68244⟩, True.intro⟩, True.intro⟩, step68245⟩, True.intro⟩, step68246⟩, True.intro⟩, step68247⟩, step68248⟩, True.intro⟩
  decide +kernel

theorem step32090 : Forces 13 101 9 [1,3,0,7,5,0,0,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step68249 : Forces 13 101 10 [1,3,0,7,5,0,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step68250 : Forces 13 101 10 [1,3,9,7,5,0,0,0,6,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step68251 : Forces 13 101 10 [1,3,0,7,5,9,0,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step124609 : Forces 13 101 11 [1,3,0,7,5,0,9,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124610 : Forces 13 101 11 [1,3,10,7,5,0,9,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step198491 : Forces 13 101 12 [1,3,0,7,5,10,9,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198492 : Forces 13 101 12 [1,3,11,7,5,10,9,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step198493 : Forces 13 101 12 [1,3,0,7,5,10,9,11,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step198494 : Forces 13 101 12 [1,3,0,7,5,10,9,0,6,8,11,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step124611 : Forces 13 101 11 [1,3,0,7,5,10,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step198491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198493⟩, True.intro⟩, True.intro⟩, step198494⟩, True.intro⟩
  decide +kernel

theorem step124612 : Forces 13 101 11 [1,3,0,7,5,0,9,10,6,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124613 : Forces 13 101 11 [1,3,0,7,5,0,9,0,6,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68252 : Forces 13 101 10 [1,3,0,7,5,0,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step124609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124610⟩, True.intro⟩, True.intro⟩, step124611⟩, True.intro⟩, step124612⟩, True.intro⟩, True.intro⟩, step124613⟩, True.intro⟩
  decide +kernel

theorem step68253 : Forces 13 101 10 [1,3,0,7,5,0,0,9,6,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124614 : Forces 13 101 11 [1,3,0,7,5,0,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step124615 : Forces 13 101 11 [1,3,10,7,5,0,0,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step368146 : Forces 13 101 14 [1,3,0,7,5,10,0,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step368147 : Forces 13 101 14 [1,3,13,7,5,10,0,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368148 : Forces 13 101 14 [1,3,0,7,5,10,13,0,6,8,9,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step368149 : Forces 13 101 14 [1,3,0,7,5,10,0,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288369 : Forces 13 101 13 [1,3,0,7,5,10,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step368146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368148⟩, step368149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198495 : Forces 13 101 12 [1,3,0,7,5,10,0,0,6,8,9,2] [] Required := by
  refine advance 3 5 ?_ step288369
  decide +kernel

theorem step124616 : Forces 13 101 11 [1,3,0,7,5,10,0,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198495
  decide +kernel

theorem step368150 : Forces 13 101 14 [1,3,0,7,5,0,10,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368151 : Forces 13 101 14 [1,3,13,7,5,0,10,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368152 : Forces 13 101 14 [1,3,0,7,5,13,10,0,6,8,9,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step368153 : Forces 13 101 14 [1,3,0,7,5,0,10,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288370 : Forces 13 101 13 [1,3,0,7,5,0,10,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step368150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368151⟩, True.intro⟩, True.intro⟩, step368152⟩, True.intro⟩, step368153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198496 : Forces 13 101 12 [1,3,0,7,5,0,10,0,6,8,9,2] [] Required := by
  refine advance 3 5 ?_ step288370
  decide +kernel

theorem step124617 : Forces 13 101 11 [1,3,0,7,5,0,10,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198496
  decide +kernel

theorem step124618 : Forces 13 101 11 [1,3,0,7,5,0,0,10,6,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step68254 : Forces 13 101 10 [1,3,0,7,5,0,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step124614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124615⟩, True.intro⟩, True.intro⟩, step124616⟩, step124617⟩, step124618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32091 : Forces 13 101 9 [1,3,0,7,5,0,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step68249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68250⟩, True.intro⟩, True.intro⟩, step68251⟩, step68252⟩, step68253⟩, True.intro⟩, True.intro⟩, step68254⟩, True.intro⟩
  decide +kernel

theorem step68255 : Forces 13 101 10 [1,3,0,7,5,0,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step68256 : Forces 13 101 10 [1,3,9,7,5,0,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step198497 : Forces 13 101 12 [1,3,0,7,5,9,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198498 : Forces 13 101 12 [1,3,11,7,5,9,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step368154 : Forces 13 101 14 [1,3,0,7,5,9,11,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368155 : Forces 13 101 14 [1,3,13,7,5,9,11,0,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step368156 : Forces 13 101 14 [1,3,0,7,5,9,11,13,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step368157 : Forces 13 101 14 [1,3,0,7,5,9,11,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step288371 : Forces 13 101 13 [1,3,0,7,5,9,11,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step368154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368156⟩, True.intro⟩, step368157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198499 : Forces 13 101 12 [1,3,0,7,5,9,11,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288371
  decide +kernel

theorem step198500 : Forces 13 101 12 [1,3,0,7,5,9,0,11,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step198501 : Forces 13 101 12 [1,3,0,7,5,9,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step124619 : Forces 13 101 11 [1,3,0,7,5,9,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198499⟩, step198500⟩, True.intro⟩, step198501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68257 : Forces 13 101 10 [1,3,0,7,5,9,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124619
  decide +kernel

theorem step198502 : Forces 13 101 12 [1,3,0,7,5,0,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198503 : Forces 13 101 12 [1,3,11,7,5,0,9,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step368158 : Forces 13 101 14 [1,3,0,7,5,11,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368159 : Forces 13 101 14 [1,3,13,7,5,11,9,0,6,0,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step413727 : Forces 13 101 15 [1,3,0,7,5,11,9,13,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413728 : Forces 13 101 15 [1,3,14,7,5,11,9,13,6,0,8,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step413729 : Forces 13 101 15 [1,3,0,7,5,11,9,13,6,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step368160 : Forces 13 101 14 [1,3,0,7,5,11,9,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step413727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368161 : Forces 13 101 14 [1,3,0,7,5,11,9,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step288372 : Forces 13 101 13 [1,3,0,7,5,11,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step368158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368160⟩, True.intro⟩, step368161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198504 : Forces 13 101 12 [1,3,0,7,5,11,9,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288372
  decide +kernel

theorem step368162 : Forces 13 101 14 [1,3,0,7,5,0,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368163 : Forces 13 101 14 [1,3,13,7,5,0,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step413730 : Forces 13 101 15 [1,3,0,7,5,13,9,11,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413731 : Forces 13 101 15 [1,3,14,7,5,13,9,11,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step413732 : Forces 13 101 15 [1,3,0,7,5,13,9,11,6,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step368164 : Forces 13 101 14 [1,3,0,7,5,13,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step413730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368165 : Forces 13 101 14 [1,3,0,7,5,0,9,11,6,13,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step288373 : Forces 13 101 13 [1,3,0,7,5,0,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step368162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368163⟩, True.intro⟩, True.intro⟩, step368164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198505 : Forces 13 101 12 [1,3,0,7,5,0,9,11,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288373
  decide +kernel

theorem step368166 : Forces 13 101 14 [1,3,0,7,5,0,9,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368167 : Forces 13 101 14 [1,3,13,7,5,0,9,0,6,11,8,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step368168 : Forces 13 101 14 [1,3,0,7,5,13,9,0,6,11,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step368169 : Forces 13 101 14 [1,3,0,7,5,0,9,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step288374 : Forces 13 101 13 [1,3,0,7,5,0,9,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step368166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368167⟩, True.intro⟩, True.intro⟩, step368168⟩, True.intro⟩, step368169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198506 : Forces 13 101 12 [1,3,0,7,5,0,9,0,6,11,8,2] [] Required := by
  refine advance 3 5 ?_ step288374
  decide +kernel

theorem step124620 : Forces 13 101 11 [1,3,0,7,5,0,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198503⟩, True.intro⟩, True.intro⟩, step198504⟩, True.intro⟩, step198505⟩, True.intro⟩, step198506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68258 : Forces 13 101 10 [1,3,0,7,5,0,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124620
  decide +kernel

theorem step198507 : Forces 13 101 12 [1,3,0,7,5,0,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198508 : Forces 13 101 12 [1,3,11,7,5,0,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step368170 : Forces 13 101 14 [1,3,0,7,5,11,0,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368171 : Forces 13 101 14 [1,3,13,7,5,11,0,9,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step368172 : Forces 13 101 14 [1,3,0,7,5,11,13,9,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step368173 : Forces 13 101 14 [1,3,0,7,5,11,0,9,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step288375 : Forces 13 101 13 [1,3,0,7,5,11,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step368170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368172⟩, True.intro⟩, True.intro⟩, step368173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198509 : Forces 13 101 12 [1,3,0,7,5,11,0,9,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288375
  decide +kernel

theorem step368174 : Forces 13 101 14 [1,3,0,7,5,0,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step368175 : Forces 13 101 14 [1,3,13,7,5,0,11,9,6,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step368176 : Forces 13 101 14 [1,3,0,7,5,13,11,9,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step368177 : Forces 13 101 14 [1,3,0,7,5,0,11,9,6,13,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step288376 : Forces 13 101 13 [1,3,0,7,5,0,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step368174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368175⟩, True.intro⟩, True.intro⟩, step368176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198510 : Forces 13 101 12 [1,3,0,7,5,0,11,9,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step288376
  decide +kernel

theorem step198511 : Forces 13 101 12 [1,3,0,7,5,0,0,9,6,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124621 : Forces 13 101 11 [1,3,0,7,5,0,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step198507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198508⟩, True.intro⟩, True.intro⟩, step198509⟩, step198510⟩, True.intro⟩, True.intro⟩, step198511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68259 : Forces 13 101 10 [1,3,0,7,5,0,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124621
  decide +kernel

theorem step198512 : Forces 13 101 12 [1,3,0,7,5,0,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step198513 : Forces 13 101 12 [1,3,11,7,5,0,0,0,6,9,8,2] [] Required := by
  refine collision 2 5 8 11 23 ?_
  decide +kernel

theorem step198514 : Forces 13 101 12 [1,3,0,7,5,11,0,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step368178 : Forces 13 101 14 [1,3,0,7,5,0,11,0,6,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368179 : Forces 13 101 14 [1,3,13,7,5,0,11,0,6,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368180 : Forces 13 101 14 [1,3,0,7,5,13,11,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step368181 : Forces 13 101 14 [1,3,0,7,5,0,11,13,6,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288377 : Forces 13 101 13 [1,3,0,7,5,0,11,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step368178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368179⟩, True.intro⟩, True.intro⟩, step368180⟩, True.intro⟩, step368181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198515 : Forces 13 101 12 [1,3,0,7,5,0,11,0,6,9,8,2] [] Required := by
  refine advance 3 5 ?_ step288377
  decide +kernel

theorem step198516 : Forces 13 101 12 [1,3,0,7,5,0,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124622 : Forces 13 101 11 [1,3,0,7,5,0,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step198512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198513⟩, True.intro⟩, True.intro⟩, step198514⟩, step198515⟩, step198516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68260 : Forces 13 101 10 [1,3,0,7,5,0,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124622
  decide +kernel

theorem step32092 : Forces 13 101 9 [1,3,0,7,5,0,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step68255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68256⟩, True.intro⟩, True.intro⟩, step68257⟩, step68258⟩, step68259⟩, True.intro⟩, step68260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14421 : Forces 13 101 8 [1,3,0,7,5,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32087⟩, True.intro⟩, True.intro⟩, step32088⟩, step32089⟩, step32090⟩, True.intro⟩, step32091⟩, step32092⟩, True.intro⟩
  decide +kernel

end Pure13L101

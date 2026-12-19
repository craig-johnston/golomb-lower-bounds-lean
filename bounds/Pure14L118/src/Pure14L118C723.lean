import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4446 : Forces 14 118 8 [1,0,0,0,0,0,5,0,0,3,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d729072689e6962882),(2,p 0x366ad455525072279a4922082),(2,p 0x6ad64d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19475 : Forces 14 118 10 [1,7,0,0,0,0,5,0,0,3,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step36850 : Forces 14 118 11 [1,7,9,0,0,0,5,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step36851 : Forces 14 118 11 [1,7,9,10,0,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e4d11ca40c51852882942),(1,p 0x1b356a2aa9283913c52902946)] ?_
  decide +kernel

theorem step69907 : Forces 14 118 12 [1,7,9,0,10,0,5,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69908 : Forces 14 118 12 [1,7,9,11,10,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step69909 : Forces 14 118 12 [1,7,9,0,10,11,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step69910 : Forces 14 118 12 [1,7,9,0,10,0,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step69911 : Forces 14 118 12 [1,7,9,0,10,0,5,0,11,3,0,4,2] [] Required := by
  refine priced 10002 [(114,p 0x366ad435692e520e54931478c41852082902),(568,p 0x366ad435692e520e4c831478c41852082902),(113,p 0x366ad435692e520e4c831478a41852082902),(228,p 0x366ad435692a520e4c731458a41842082102)] ?_
  decide +kernel

theorem step69912 : Forces 14 118 12 [1,7,9,0,10,0,5,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36852 : Forces 14 118 11 [1,7,9,0,10,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69908⟩, True.intro⟩, step69909⟩, True.intro⟩, step69910⟩, step69911⟩, True.intro⟩, step69912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69913 : Forces 14 118 12 [1,7,9,0,0,10,5,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69914 : Forces 14 118 12 [1,7,9,11,0,10,5,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(61,p 0x366ad46d529071483111ca40e51862883142),(60,p 0x366ad46d529071083111ca40c51852882942),(121,p 0x366ad45d529071083111ca40c51852882942),(61,p 0x366ad45d5290710830f1ca40c51852882942),(1030,p 0xd9ab51754a41c420c3c62902946),(61,p 0xd9ab51754841c420c3c62902946)] ?_
  decide +kernel

theorem step116356 : Forces 14 118 13 [1,7,9,0,11,10,5,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116357 : Forces 14 118 13 [1,7,9,12,11,10,5,0,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step116358 : Forces 14 118 13 [1,7,9,0,11,10,5,12,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116359 : Forces 14 118 13 [1,7,9,0,11,10,5,0,12,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step116360 : Forces 14 118 13 [1,7,9,0,11,10,5,0,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69915 : Forces 14 118 12 [1,7,9,0,11,10,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116358⟩, step116359⟩, True.intro⟩, step116360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69916 : Forces 14 118 12 [1,7,9,0,0,10,5,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step69917 : Forces 14 118 12 [1,7,9,0,0,10,5,0,11,3,0,4,2] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e29062278c41852082902),(257,p 0x366ad435692a4a0e21061e68841842082102)] ?_
  decide +kernel

theorem step69918 : Forces 14 118 12 [1,7,9,0,0,10,5,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36853 : Forces 14 118 11 [1,7,9,0,0,10,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69914⟩, step69915⟩, True.intro⟩, True.intro⟩, step69916⟩, step69917⟩, True.intro⟩, step69918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36854 : Forces 14 118 11 [1,7,9,0,0,0,5,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step36855 : Forces 14 118 11 [1,7,9,0,0,0,5,0,10,3,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a278c41852082902),(172,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step36856 : Forces 14 118 11 [1,7,9,0,0,0,5,0,0,3,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19476 : Forces 14 118 10 [1,7,9,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36851⟩, step36852⟩, step36853⟩, True.intro⟩, step36854⟩, step36855⟩, True.intro⟩, step36856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19477 : Forces 14 118 10 [1,7,0,9,0,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 9998 [(270,p 0xd9ab51b54a41c9a239482c518828c2),(271,p 0xd9ab51754a41c99e39482c418820c2),(270,p 0xd9ab51754a41c89e39482c418820c2),(270,p 0xd9ab51754941c89e39482c418820c2),(270,p 0xd9ab51754941c89e31482c418820c2)] ?_
  decide +kernel

theorem step36857 : Forces 14 118 11 [1,7,0,0,9,0,5,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69919 : Forces 14 118 12 [1,7,10,0,9,0,5,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69920 : Forces 14 118 12 [1,7,10,11,9,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 100 [(1,p 0x366ad46d929072a418a1cc40c61863083182),(1,p 0xd9ab51b5ca41ca9062873103186),(3,p 0xd9ab51b5ca41c99062873103186),(1,p 0xd9ab51b54a41c99062873103186),(1,p 0x6cd5a8daa520e4483143188),(1,p 0x6cd5a8baa520e4483143188),(4,p 0x366ad4555210722398a),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step116361 : Forces 14 118 13 [1,7,10,0,9,11,5,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116362 : Forces 14 118 13 [1,7,10,12,9,11,5,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step116363 : Forces 14 118 13 [1,7,10,0,9,11,5,12,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step116364 : Forces 14 118 13 [1,7,10,0,9,11,5,0,12,3,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab495290712830841478c41852082902),(555,p 0x1b356a1ab495290712830841468a41842082102)] ?_
  decide +kernel

theorem step116365 : Forces 14 118 13 [1,7,10,0,9,11,5,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69921 : Forces 14 118 12 [1,7,10,0,9,11,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116363⟩, step116364⟩, True.intro⟩, step116365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69922 : Forces 14 118 12 [1,7,10,0,9,0,5,11,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e44831468a41842082102)] ?_
  decide +kernel

theorem step69923 : Forces 14 118 12 [1,7,10,0,9,0,5,0,11,3,0,4,2] [] Required := by
  refine priced 10002 [(114,p 0x366ad435692e520e54931478c41852082902),(568,p 0x366ad435692e520e4c831478c41852082902),(113,p 0x366ad435692e520e4c831478a41852082902),(228,p 0x366ad435692a520e4c731458a41842082102)] ?_
  decide +kernel

theorem step69924 : Forces 14 118 12 [1,7,10,0,9,0,5,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36858 : Forces 14 118 11 [1,7,10,0,9,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69920⟩, True.intro⟩, step69921⟩, True.intro⟩, step69922⟩, step69923⟩, True.intro⟩, step69924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36859 : Forces 14 118 11 [1,7,0,10,9,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x6cd5a8dae520e4c8314398834518828c2),(323,p 0x6cd5a8caa520e44831439882c518828c2),(161,p 0x366ad455121071e398a24318818c2)] ?_
  decide +kernel

theorem step36860 : Forces 14 118 11 [1,7,0,0,9,10,5,0,0,3,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x6cd5a8daa520e290610828f34518828c2),(109,p 0x6cd5a8baa520e210610828d2c418820c2),(217,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step36861 : Forces 14 118 11 [1,7,0,0,9,0,5,10,0,3,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8c94940a49c890628d2c418820c2),(715,p 0x6cd5a8a94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step36862 : Forces 14 118 11 [1,7,0,0,9,0,5,0,10,3,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step36863 : Forces 14 118 11 [1,7,0,0,9,0,5,0,0,3,10,4,2] [] Required := by
  refine priced 9999 [(882,p 0x1b5ca41c890628f2c518828c2),(294,p 0x154c841c78c628b24318818c2),(295,p 0x1344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19478 : Forces 14 118 10 [1,7,0,0,9,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36858⟩, step36859⟩, True.intro⟩, step36860⟩, True.intro⟩, step36861⟩, step36862⟩, True.intro⟩, step36863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36864 : Forces 14 118 11 [1,7,0,0,0,9,5,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step69925 : Forces 14 118 12 [1,7,10,0,0,9,5,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69926 : Forces 14 118 12 [1,7,10,11,0,9,5,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(61,p 0x366ad46d529071483111ca40e51862883142),(60,p 0x366ad46d529071083111ca40c51852882942),(121,p 0x366ad45d529071083111ca40c51852882942),(61,p 0x366ad45d5290710830f1ca40c51852882942),(1030,p 0xd9ab51754a41c420c3c62902946),(61,p 0xd9ab51754841c420c3c62902946)] ?_
  decide +kernel

theorem step69927 : Forces 14 118 12 [1,7,10,0,11,9,5,0,0,3,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x366ad46d5290714830841478c41852082902),(109,p 0x366ad45d5290710830841468a41842082102),(217,p 0x6cd5a8aa6420e2106162106)] ?_
  decide +kernel

theorem step69928 : Forces 14 118 12 [1,7,10,0,0,9,5,11,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272268a41842082102)] ?_
  decide +kernel

theorem step69929 : Forces 14 118 12 [1,7,10,0,0,9,5,0,11,3,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69930 : Forces 14 118 12 [1,7,10,0,0,9,5,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36865 : Forces 14 118 11 [1,7,10,0,0,9,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69926⟩, step69927⟩, True.intro⟩, True.intro⟩, step69928⟩, step69929⟩, True.intro⟩, step69930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36866 : Forces 14 118 11 [1,7,0,10,0,9,5,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e290622394834518828c2),(1,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step36867 : Forces 14 118 11 [1,7,0,0,10,9,5,0,0,3,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x6cd5a8daa520e290610828f34518828c2),(109,p 0x6cd5a8baa520e210610828d2c418820c2),(217,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step36868 : Forces 14 118 11 [1,7,0,0,0,9,5,10,0,3,0,4,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(645,p 0x366ad454a4a0524e44d2c418820c2),(322,p 0x366ad454a4a0524e3cd24418820c2),(323,p 0x366ad454a4a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step36869 : Forces 14 118 11 [1,7,0,0,0,9,5,0,10,3,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x6cd5a86ad25ca41c520c44f34518828c2),(1,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(1,p 0x6cd5a86ad254a41c420c3cd24418820c2),(1,p 0x5cb5a842103491c318818c2)] ?_
  decide +kernel

theorem step36870 : Forces 14 118 11 [1,7,0,0,0,9,5,0,0,3,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step19479 : Forces 14 118 10 [1,7,0,0,0,9,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36865⟩, step36866⟩, step36867⟩, True.intro⟩, True.intro⟩, step36868⟩, step36869⟩, True.intro⟩, step36870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19480 : Forces 14 118 10 [1,7,0,0,0,0,5,9,0,3,0,4,2] [] Required := by
  refine priced 10003 [(476,p 0xd9ab51b292814939144f2c418820c2),(238,p 0xd9ab515292814939144f2c418820c2),(715,p 0xd9ab515292814939144b2c418820c2)] ?_
  decide +kernel

theorem step19481 : Forces 14 118 10 [1,7,0,0,0,0,5,0,9,3,0,4,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step19482 : Forces 14 118 10 [1,7,0,0,0,0,5,0,0,3,9,4,2] [] Required := by
  refine priced 16 [(1,p 0x36b94839144d2c418820c2),(3,p 0x2a890838f34b1c318818c2)] ?_
  decide +kernel

theorem step10338 : Forces 14 118 9 [1,7,0,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step19475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19476⟩, step19477⟩, step19478⟩, step19479⟩, True.intro⟩, step19480⟩, step19481⟩, True.intro⟩, step19482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4447 : Forces 14 118 8 [1,7,0,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step10338
  decide +kernel

theorem step4448 : Forces 14 118 8 [1,0,7,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(263,p 0x1b356a36a94839544f1883162882),(263,p 0x1b356a36a94839344f1883162882),(263,p 0x1b356a2ea94839144d1483122082),(264,p 0x1b356a2ea9483913cb1483122082),(263,p 0x1b356a2a99083913cb10830e1882)] ?_
  decide +kernel

theorem step4449 : Forces 14 118 8 [1,0,0,7,0,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b9483934472906962882),(1,p 0x1b356a2aa9283913c62904922082)] ?_
  decide +kernel

theorem step4450 : Forces 14 118 8 [1,0,0,0,7,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a36b94839320c51e6962882),(312,p 0x1b356a36a94839320c51e6962882),(313,p 0x1b356a2ea94839120c51a5922082),(312,p 0x1b356a2aa9083911cc51648e1882),(312,p 0x38a1082)] ?_
  decide +kernel

theorem step4451 : Forces 14 118 8 [1,0,0,0,0,7,5,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(329,p 0x1b356a36a94838a41889e7962882),(329,p 0x1b356a36a94838a41889e5922082),(131,p 0x1b356a2ea94838841889e5922082),(264,p 0x1b356a2aa92838841879a4922082),(263,p 0x1b356a2a890838841879648e1882),(526,p 0x38a1082)] ?_
  decide +kernel

theorem step4452 : Forces 14 118 8 [1,0,0,0,0,0,5,7,0,3,0,4,2] [] Required := by
  refine priced 10000 [(46,p 0x1b356a366a5035272aaa289a3082),(139,p 0x1b356a366a5035272a9a27962882),(602,p 0x1b356a2a525029272289a5922082),(602,p 0x1b356a2a52502527227964922082),(602,p 0xa1082)] ?_
  decide +kernel

theorem step4453 : Forces 14 118 8 [1,0,0,0,0,0,5,0,7,3,0,4,2] [] Required := by
  refine priced 10000 [(108,p 0x1b356a1ab49729072a99e6962882),(22,p 0x1b356a1ab49729072a89e6962882),(669,p 0x1b356a1ab49729072689e6962882),(108,p 0x1b356a1ab49729072689a5922082),(22,p 0x1b356a1ab4952907267964922082),(65,p 0x1b356a1ab4952507227924922082),(21,p 0x1b356a16b4952507227924922082)] ?_
  decide +kernel

theorem step4454 : Forces 14 118 8 [1,0,0,0,0,0,5,0,0,3,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d729072689e6962882),(2,p 0x55525072279a4922082),(2,p 0x4d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2018 : Forces 14 118 7 [1,0,0,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step4446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4447⟩, step4448⟩, step4449⟩, step4450⟩, step4451⟩, True.intro⟩, step4452⟩, step4453⟩, True.intro⟩, step4454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1128 : Forces 14 118 6 [1,0,0,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine advance 11 13 ?_ step2018
  decide +kernel

end Pure14L118

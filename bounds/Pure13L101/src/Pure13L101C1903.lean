import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46116 : Forces 13 101 9 [3,1,0,0,5,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46117 : Forces 13 101 9 [3,1,8,0,5,0,7,0,6,0,0,2] [] Required := by
  refine priced 10002 [(156,p 0x65931492a520e4c831478a41852082902),(469,p 0x65931492a520e4c831468a41852082902),(156,p 0x65931492a4a0e4c831468a41852082902),(313,p 0x65931492a4a0e44731468a41852082902),(1250,p 0xc94a508420318c),(468,p 0x64a528318c)] ?_
  decide +kernel

theorem step46118 : Forces 13 101 9 [3,1,0,8,5,0,7,0,6,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step94586 : Forces 13 101 10 [3,1,0,0,5,8,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94587 : Forces 13 101 10 [3,1,9,0,5,8,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step94588 : Forces 13 101 10 [3,1,0,9,5,8,7,0,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step94589 : Forces 13 101 10 [3,1,0,0,5,8,7,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step94590 : Forces 13 101 10 [3,1,0,0,5,8,7,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step158855 : Forces 13 101 11 [3,1,0,0,5,8,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step158856 : Forces 13 101 11 [3,1,10,0,5,8,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158857 : Forces 13 101 11 [3,1,0,10,5,8,7,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158858 : Forces 13 101 11 [3,1,0,0,5,8,7,10,6,0,9,2] [] Required := by
  refine priced 10001 [(130,p 0x326292314816a39134618828c2),(779,p 0x326292314816a38f2c518828c2),(520,p 0x91c318818c2)] ?_
  decide +kernel

theorem step158859 : Forces 13 101 11 [3,1,0,0,5,8,7,0,6,10,9,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step94591 : Forces 13 101 10 [3,1,0,0,5,8,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step158855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158856⟩, step158857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158858⟩, True.intro⟩, step158859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46119 : Forces 13 101 9 [3,1,0,0,5,8,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step94586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94587⟩, step94588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94589⟩, True.intro⟩, step94590⟩, step94591⟩, True.intro⟩
  decide +kernel

theorem step46120 : Forces 13 101 9 [3,1,0,0,5,0,7,8,6,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step94592 : Forces 13 101 10 [3,1,0,0,5,0,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94593 : Forces 13 101 10 [3,1,9,0,5,0,7,0,6,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0x3262d431692a520e4c831468a41852082902),(833,p 0x3262d431692a520e44731468a41852082902),(1111,p 0x62d621081a318a),(556,p 0x18b588420318c)] ?_
  decide +kernel

theorem step94594 : Forces 13 101 10 [3,1,0,9,5,0,7,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step94595 : Forces 13 101 10 [3,1,0,0,5,9,7,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step94596 : Forces 13 101 10 [3,1,0,0,5,0,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step158860 : Forces 13 101 11 [3,1,0,0,5,0,7,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158861 : Forces 13 101 11 [3,1,10,0,5,0,7,0,6,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step338386 : Forces 13 101 13 [3,1,0,10,5,0,7,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338387 : Forces 13 101 13 [3,1,12,10,5,0,7,0,6,8,9,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step338388 : Forces 13 101 13 [3,1,0,10,5,12,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338389 : Forces 13 101 13 [3,1,0,10,5,0,7,12,6,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242637 : Forces 13 101 12 [3,1,0,10,5,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step338386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338387⟩, True.intro⟩, True.intro⟩, step338388⟩, True.intro⟩, step338389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158862 : Forces 13 101 11 [3,1,0,10,5,0,7,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step242637
  decide +kernel

theorem step158863 : Forces 13 101 11 [3,1,0,0,5,10,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158864 : Forces 13 101 11 [3,1,0,0,5,0,7,10,6,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step94597 : Forces 13 101 10 [3,1,0,0,5,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step158860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158861⟩, step158862⟩, True.intro⟩, step158863⟩, True.intro⟩, step158864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46121 : Forces 13 101 9 [3,1,0,0,5,0,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step94592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94593⟩, step94594⟩, True.intro⟩, step94595⟩, True.intro⟩, step94596⟩, True.intro⟩, True.intro⟩, step94597⟩, True.intro⟩
  decide +kernel

theorem step94598 : Forces 13 101 10 [3,1,0,0,5,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94599 : Forces 13 101 10 [3,1,9,0,5,0,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step242638 : Forces 13 101 12 [3,1,0,9,5,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242639 : Forces 13 101 12 [3,1,11,9,5,0,7,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step338390 : Forces 13 101 13 [3,1,0,9,5,11,7,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338391 : Forces 13 101 13 [3,1,12,9,5,11,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338392 : Forces 13 101 13 [3,1,0,9,5,11,7,12,6,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step338393 : Forces 13 101 13 [3,1,0,9,5,11,7,0,6,12,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242640 : Forces 13 101 12 [3,1,0,9,5,11,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step338390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338392⟩, True.intro⟩, step338393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242641 : Forces 13 101 12 [3,1,0,9,5,0,7,11,6,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step338394 : Forces 13 101 13 [3,1,0,9,5,0,7,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338395 : Forces 13 101 13 [3,1,12,9,5,0,7,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step338396 : Forces 13 101 13 [3,1,0,9,5,12,7,0,6,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step338397 : Forces 13 101 13 [3,1,0,9,5,0,7,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step242642 : Forces 13 101 12 [3,1,0,9,5,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step338394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338395⟩, True.intro⟩, True.intro⟩, step338396⟩, True.intro⟩, step338397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158865 : Forces 13 101 11 [3,1,0,9,5,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step242638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242639⟩, True.intro⟩, True.intro⟩, step242640⟩, True.intro⟩, step242641⟩, True.intro⟩, step242642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94600 : Forces 13 101 10 [3,1,0,9,5,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158865
  decide +kernel

theorem step242643 : Forces 13 101 12 [3,1,0,0,5,9,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step398017 : Forces 13 101 14 [3,1,11,0,5,9,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step398018 : Forces 13 101 14 [3,1,11,13,5,9,7,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step450453 : Forces 13 101 18 [3,1,11,0,5,9,7,13,6,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450454 : Forces 13 101 18 [3,1,11,17,5,9,7,13,6,0,8,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step450866 : Forces 13 101 19 [3,1,11,0,5,9,7,13,6,17,8,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450867 : Forces 13 101 19 [3,1,11,18,5,9,7,13,6,17,8,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step450455 : Forces 13 101 18 [3,1,11,0,5,9,7,13,6,17,8,2] [] Required := by
  refine splitGap ?_ step450866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448971 : Forces 13 101 17 [3,1,11,0,5,9,7,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step450453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443503 : Forces 13 101 16 [3,1,11,0,5,9,7,13,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step448971
  decide +kernel

theorem step429849 : Forces 13 101 15 [3,1,11,0,5,9,7,13,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step443503
  decide +kernel

theorem step398019 : Forces 13 101 14 [3,1,11,0,5,9,7,13,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step429849
  decide +kernel

theorem step398020 : Forces 13 101 14 [3,1,11,0,5,9,7,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step338398 : Forces 13 101 13 [3,1,11,0,5,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step398017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398019⟩, True.intro⟩, step398020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242644 : Forces 13 101 12 [3,1,11,0,5,9,7,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step338398
  decide +kernel

theorem step242645 : Forces 13 101 12 [3,1,0,11,5,9,7,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step338399 : Forces 13 101 13 [3,1,0,0,5,9,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338400 : Forces 13 101 13 [3,1,12,0,5,9,7,11,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step338401 : Forces 13 101 13 [3,1,0,12,5,9,7,11,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338402 : Forces 13 101 13 [3,1,0,0,5,9,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242646 : Forces 13 101 12 [3,1,0,0,5,9,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step338399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338400⟩, step338401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242647 : Forces 13 101 12 [3,1,0,0,5,9,7,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step158866 : Forces 13 101 11 [3,1,0,0,5,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step242643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242644⟩, step242645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242646⟩, True.intro⟩, step242647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94601 : Forces 13 101 10 [3,1,0,0,5,9,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158866
  decide +kernel

theorem step94602 : Forces 13 101 10 [3,1,0,0,5,0,7,9,6,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step242648 : Forces 13 101 12 [3,1,0,0,5,0,7,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242649 : Forces 13 101 12 [3,1,11,0,5,0,7,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step338403 : Forces 13 101 13 [3,1,0,11,5,0,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338404 : Forces 13 101 13 [3,1,12,11,5,0,7,0,6,9,8,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step338405 : Forces 13 101 13 [3,1,0,11,5,12,7,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338406 : Forces 13 101 13 [3,1,0,11,5,0,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242650 : Forces 13 101 12 [3,1,0,11,5,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step338403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338404⟩, True.intro⟩, True.intro⟩, step338405⟩, True.intro⟩, step338406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242651 : Forces 13 101 12 [3,1,0,0,5,11,7,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step242652 : Forces 13 101 12 [3,1,0,0,5,0,7,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158867 : Forces 13 101 11 [3,1,0,0,5,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step242648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242649⟩, step242650⟩, True.intro⟩, step242651⟩, True.intro⟩, step242652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94603 : Forces 13 101 10 [3,1,0,0,5,0,7,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158867
  decide +kernel

theorem step46122 : Forces 13 101 9 [3,1,0,0,5,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step94598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94599⟩, step94600⟩, True.intro⟩, step94601⟩, True.intro⟩, step94602⟩, True.intro⟩, step94603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20271 : Forces 13 101 8 [3,1,0,0,5,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46117⟩, step46118⟩, True.intro⟩, step46119⟩, True.intro⟩, step46120⟩, True.intro⟩, step46121⟩, step46122⟩, True.intro⟩
  decide +kernel

theorem step20272 : Forces 13 101 8 [3,1,0,0,5,0,0,7,6,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46123 : Forces 13 101 9 [3,1,0,0,5,0,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step46124 : Forces 13 101 9 [3,1,8,0,5,0,0,0,6,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a862d26554c831468a41852082902),(444,p 0x64c5a862d255344731468a41852082902),(1000,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step46125 : Forces 13 101 9 [3,1,0,8,5,0,0,0,6,7,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step46126 : Forces 13 101 9 [3,1,0,0,5,8,0,0,6,7,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step94604 : Forces 13 101 10 [3,1,0,0,5,0,8,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94605 : Forces 13 101 10 [3,1,9,0,5,0,8,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step94606 : Forces 13 101 10 [3,1,0,9,5,0,8,0,6,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step158868 : Forces 13 101 11 [3,1,0,0,5,9,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step158869 : Forces 13 101 11 [3,1,10,0,5,9,8,0,6,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step158870 : Forces 13 101 11 [3,1,0,10,5,9,8,0,6,7,0,2] [] Required := by
  refine priced 10001 [(556,p 0xc98b50c5a4c948389418420a2c518828c2),(370,p 0x64c5a862d254941c420c2c518828c2),(555,p 0x3262d4316926420e1c318818c2)] ?_
  decide +kernel

theorem step158871 : Forces 13 101 11 [3,1,0,0,5,9,8,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step158872 : Forces 13 101 11 [3,1,0,0,5,9,8,0,6,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step94607 : Forces 13 101 10 [3,1,0,0,5,9,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step158868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158869⟩, step158870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158871⟩, True.intro⟩, True.intro⟩, step158872⟩, True.intro⟩
  decide +kernel

theorem step94608 : Forces 13 101 10 [3,1,0,0,5,0,8,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step94609 : Forces 13 101 10 [3,1,0,0,5,0,8,0,6,7,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step46127 : Forces 13 101 9 [3,1,0,0,5,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step94604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94605⟩, step94606⟩, True.intro⟩, step94607⟩, True.intro⟩, step94608⟩, True.intro⟩, True.intro⟩, step94609⟩, True.intro⟩
  decide +kernel

theorem step46128 : Forces 13 101 9 [3,1,0,0,5,0,0,8,6,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step46129 : Forces 13 101 9 [3,1,0,0,5,0,0,0,6,7,8,2] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20273 : Forces 13 101 8 [3,1,0,0,5,0,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step46123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46124⟩, step46125⟩, True.intro⟩, step46126⟩, step46127⟩, step46128⟩, True.intro⟩, True.intro⟩, step46129⟩, True.intro⟩
  decide +kernel

end Pure13L101

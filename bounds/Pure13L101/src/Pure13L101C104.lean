import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10757 : Forces 13 101 8 [1,2,0,0,5,0,0,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10758 : Forces 13 101 8 [1,2,7,0,5,0,0,0,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b51955544831468a41852082902),(1,p 0x64b5a89a279a318a)] ?_
  decide +kernel

theorem step10759 : Forces 13 101 8 [1,2,0,7,5,0,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(256,p 0xc98b5196554c8314418834618830c2),(513,p 0xc98b5195d544831439882c518828c2),(257,p 0xc98b51955344731439882c518828c2),(769,p 0x192d6a2689e318c)] ?_
  decide +kernel

theorem step23320 : Forces 13 101 9 [1,2,0,0,5,7,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step23321 : Forces 13 101 9 [1,2,8,0,5,7,0,0,0,6,0,4] [] Required := by
  refine priced 10003 [(741,p 0x64c5a8cb2a92730839478c41862083102),(370,p 0x3262d45513c73982108),(370,p 0x192d6a2a89e39cc),(371,p 0xc5ac9a239ce),(741,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step23322 : Forces 13 101 9 [1,2,0,8,5,7,0,0,0,6,0,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5a8caea92730839439c834618830c2),(1667,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step23323 : Forces 13 101 9 [1,2,0,0,5,7,8,0,0,6,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52116 : Forces 13 101 10 [1,2,0,0,5,7,0,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52117 : Forces 13 101 10 [1,2,9,0,5,7,0,8,0,6,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52118 : Forces 13 101 10 [1,2,0,9,5,7,0,8,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52119 : Forces 13 101 10 [1,2,0,0,5,7,9,8,0,6,0,4] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step52120 : Forces 13 101 10 [1,2,0,0,5,7,0,8,9,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103137 : Forces 13 101 11 [1,2,0,0,5,7,0,8,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103138 : Forces 13 101 11 [1,2,10,0,5,7,0,8,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103139 : Forces 13 101 11 [1,2,0,10,5,7,0,8,0,6,9,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103140 : Forces 13 101 11 [1,2,0,0,5,7,10,8,0,6,9,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step168951 : Forces 13 101 12 [1,2,0,0,5,7,0,8,10,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step168952 : Forces 13 101 12 [1,2,11,0,5,7,0,8,10,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168953 : Forces 13 101 12 [1,2,0,11,5,7,0,8,10,6,9,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step168954 : Forces 13 101 12 [1,2,0,0,5,7,11,8,10,6,9,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103141 : Forces 13 101 11 [1,2,0,0,5,7,0,8,10,6,9,4] [] Required := by
  refine splitGap ?_ step168951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168952⟩, step168953⟩, True.intro⟩, True.intro⟩, step168954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52121 : Forces 13 101 10 [1,2,0,0,5,7,0,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step103137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103138⟩, step103139⟩, True.intro⟩, True.intro⟩, step103140⟩, True.intro⟩, step103141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23324 : Forces 13 101 9 [1,2,0,0,5,7,0,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step52116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52117⟩, step52118⟩, True.intro⟩, True.intro⟩, step52119⟩, True.intro⟩, step52120⟩, True.intro⟩, step52121⟩, True.intro⟩
  decide +kernel

theorem step52122 : Forces 13 101 10 [1,2,0,0,5,7,0,0,8,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52123 : Forces 13 101 10 [1,2,9,0,5,7,0,0,8,6,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52124 : Forces 13 101 10 [1,2,0,9,5,7,0,0,8,6,0,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step52125 : Forces 13 101 10 [1,2,0,0,5,7,9,0,8,6,0,4] [] Required := by
  refine priced 9998 [(533,p 0x3262d4316932520e290612828f34618830c2),(667,p 0xc98b50b5a4990838d1c318818c2),(267,p 0xc98b50b5a4990838b1c318818c2),(266,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step52126 : Forces 13 101 10 [1,2,0,0,5,7,0,9,8,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step52127 : Forces 13 101 10 [1,2,0,0,5,7,0,0,8,6,9,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23325 : Forces 13 101 9 [1,2,0,0,5,7,0,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step52122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52123⟩, step52124⟩, True.intro⟩, True.intro⟩, step52125⟩, step52126⟩, True.intro⟩, True.intro⟩, step52127⟩, True.intro⟩
  decide +kernel

theorem step23326 : Forces 13 101 9 [1,2,0,0,5,7,0,0,0,6,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10760 : Forces 13 101 8 [1,2,0,0,5,7,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23321⟩, step23322⟩, True.intro⟩, True.intro⟩, step23323⟩, step23324⟩, step23325⟩, True.intro⟩, step23326⟩, True.intro⟩
  decide +kernel

theorem step23327 : Forces 13 101 9 [1,2,0,0,5,0,7,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23328 : Forces 13 101 9 [1,2,8,0,5,0,7,0,0,6,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142908),(1,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step23329 : Forces 13 101 9 [1,2,0,8,5,0,7,0,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8cae520e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23330 : Forces 13 101 9 [1,2,0,0,5,8,7,0,0,6,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52128 : Forces 13 101 10 [1,2,0,0,5,0,7,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step52129 : Forces 13 101 10 [1,2,9,0,5,0,7,8,0,6,0,4] [] Required := by
  refine priced 10000 [(1017,p 0x3262d464a4a0524e44831468a41852082902),(339,p 0x19316a2a4a503c63142108),(508,p 0x64b5a84a523c63142108),(339,p 0xc96b5094a4318c)] ?_
  decide +kernel

theorem step52130 : Forces 13 101 10 [1,2,0,9,5,0,7,8,0,6,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step52131 : Forces 13 101 10 [1,2,0,0,5,9,7,8,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52132 : Forces 13 101 10 [1,2,0,0,5,0,7,8,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step52133 : Forces 13 101 10 [1,2,0,0,5,0,7,8,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23331 : Forces 13 101 9 [1,2,0,0,5,0,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step52128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52129⟩, step52130⟩, True.intro⟩, step52131⟩, True.intro⟩, True.intro⟩, step52132⟩, True.intro⟩, step52133⟩, True.intro⟩
  decide +kernel

theorem step52134 : Forces 13 101 10 [1,2,0,0,5,0,7,0,8,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52135 : Forces 13 101 10 [1,2,9,0,5,0,7,0,8,6,0,4] [] Required := by
  refine priced 10000 [(222,p 0x3262d431692e520e4c831468a41852082902),(889,p 0x3262d431692a520e44731468a41852082902),(1333,p 0x62d621081a318a),(223,p 0x18b588420318c)] ?_
  decide +kernel

theorem step52136 : Forces 13 101 10 [1,2,0,9,5,0,7,0,8,6,0,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step52137 : Forces 13 101 10 [1,2,0,0,5,9,7,0,8,6,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step52138 : Forces 13 101 10 [1,2,0,0,5,0,7,9,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step103142 : Forces 13 101 11 [1,2,0,0,5,0,7,0,8,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103143 : Forces 13 101 11 [1,2,10,0,5,0,7,0,8,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103144 : Forces 13 101 11 [1,2,0,10,5,0,7,0,8,6,9,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103145 : Forces 13 101 11 [1,2,0,0,5,10,7,0,8,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103146 : Forces 13 101 11 [1,2,0,0,5,0,7,10,8,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step52139 : Forces 13 101 10 [1,2,0,0,5,0,7,0,8,6,9,4] [] Required := by
  refine splitGap ?_ step103142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103143⟩, step103144⟩, True.intro⟩, step103145⟩, True.intro⟩, step103146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23332 : Forces 13 101 9 [1,2,0,0,5,0,7,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step52134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52135⟩, step52136⟩, True.intro⟩, step52137⟩, True.intro⟩, step52138⟩, True.intro⟩, True.intro⟩, step52139⟩, True.intro⟩
  decide +kernel

theorem step52140 : Forces 13 101 10 [1,2,0,0,5,0,7,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52141 : Forces 13 101 10 [1,2,9,0,5,0,7,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52142 : Forces 13 101 10 [1,2,0,9,5,0,7,0,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step52143 : Forces 13 101 10 [1,2,0,0,5,9,7,0,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step103147 : Forces 13 101 11 [1,2,0,0,5,0,7,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103148 : Forces 13 101 11 [1,2,10,0,5,0,7,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168955 : Forces 13 101 12 [1,2,0,10,5,0,7,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168956 : Forces 13 101 12 [1,2,11,10,5,0,7,9,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step168957 : Forces 13 101 12 [1,2,0,10,5,11,7,9,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step168958 : Forces 13 101 12 [1,2,0,10,5,0,7,9,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step103149 : Forces 13 101 11 [1,2,0,10,5,0,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step168955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168956⟩, True.intro⟩, True.intro⟩, step168957⟩, True.intro⟩, True.intro⟩, step168958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168959 : Forces 13 101 12 [1,2,0,0,5,10,7,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step168960 : Forces 13 101 12 [1,2,11,0,5,10,7,9,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step168961 : Forces 13 101 12 [1,2,0,11,5,10,7,9,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step168962 : Forces 13 101 12 [1,2,0,0,5,10,7,9,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103150 : Forces 13 101 11 [1,2,0,0,5,10,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step168959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168960⟩, step168961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103151 : Forces 13 101 11 [1,2,0,0,5,0,7,9,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step52144 : Forces 13 101 10 [1,2,0,0,5,0,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step103147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103148⟩, step103149⟩, True.intro⟩, step103150⟩, True.intro⟩, True.intro⟩, step103151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103152 : Forces 13 101 11 [1,2,0,0,5,0,7,0,9,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103153 : Forces 13 101 11 [1,2,10,0,5,0,7,0,9,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103154 : Forces 13 101 11 [1,2,0,10,5,0,7,0,9,6,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step103155 : Forces 13 101 11 [1,2,0,0,5,10,7,0,9,6,8,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step103156 : Forces 13 101 11 [1,2,0,0,5,0,7,10,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step52145 : Forces 13 101 10 [1,2,0,0,5,0,7,0,9,6,8,4] [] Required := by
  refine splitGap ?_ step103152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103153⟩, step103154⟩, True.intro⟩, step103155⟩, True.intro⟩, step103156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23333 : Forces 13 101 9 [1,2,0,0,5,0,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step52140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52141⟩, step52142⟩, True.intro⟩, step52143⟩, True.intro⟩, step52144⟩, step52145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10761 : Forces 13 101 8 [1,2,0,0,5,0,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23328⟩, step23329⟩, True.intro⟩, step23330⟩, True.intro⟩, step23331⟩, step23332⟩, True.intro⟩, step23333⟩, True.intro⟩
  decide +kernel

theorem step23334 : Forces 13 101 9 [1,2,0,0,5,0,0,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step23335 : Forces 13 101 9 [1,2,8,0,5,0,0,7,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x2d6b1e318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23336 : Forces 13 101 9 [1,2,0,8,5,0,0,7,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step52146 : Forces 13 101 10 [1,2,0,0,5,8,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52147 : Forces 13 101 10 [1,2,9,0,5,8,0,7,0,6,0,4] [] Required := by
  refine priced 9999 [(769,p 0x3262d464c4a0a92730839478c41862083102),(1539,p 0x18b5894a439ce),(769,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step52148 : Forces 13 101 10 [1,2,0,9,5,8,0,7,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52149 : Forces 13 101 10 [1,2,0,0,5,8,9,7,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52150 : Forces 13 101 10 [1,2,0,0,5,8,0,7,9,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step52151 : Forces 13 101 10 [1,2,0,0,5,8,0,7,0,6,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23337 : Forces 13 101 9 [1,2,0,0,5,8,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step52146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52147⟩, step52148⟩, True.intro⟩, True.intro⟩, step52149⟩, True.intro⟩, step52150⟩, True.intro⟩, step52151⟩, True.intro⟩
  decide +kernel

theorem step52152 : Forces 13 101 10 [1,2,0,0,5,0,8,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103157 : Forces 13 101 11 [1,2,9,0,5,0,8,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step103158 : Forces 13 101 11 [1,2,9,10,5,0,8,7,0,6,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step103159 : Forces 13 101 11 [1,2,9,0,5,10,8,7,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103160 : Forces 13 101 11 [1,2,9,0,5,0,8,7,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step103161 : Forces 13 101 11 [1,2,9,0,5,0,8,7,0,6,10,4] [] Required := by
  refine priced 11 [(1,p 0x64b4a0524e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step52153 : Forces 13 101 10 [1,2,9,0,5,0,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step103157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103158⟩, True.intro⟩, step103159⟩, True.intro⟩, True.intro⟩, step103160⟩, True.intro⟩, step103161⟩, True.intro⟩
  decide +kernel

theorem step52154 : Forces 13 101 10 [1,2,0,9,5,0,8,7,0,6,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step103162 : Forces 13 101 11 [1,2,0,0,5,9,8,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step103163 : Forces 13 101 11 [1,2,10,0,5,9,8,7,0,6,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step103164 : Forces 13 101 11 [1,2,0,10,5,9,8,7,0,6,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step103165 : Forces 13 101 11 [1,2,0,0,5,9,8,7,10,6,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step103166 : Forces 13 101 11 [1,2,0,0,5,9,8,7,0,6,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step52155 : Forces 13 101 10 [1,2,0,0,5,9,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step103162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103163⟩, step103164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103165⟩, True.intro⟩, step103166⟩, True.intro⟩
  decide +kernel

theorem step52156 : Forces 13 101 10 [1,2,0,0,5,0,8,7,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step52157 : Forces 13 101 10 [1,2,0,0,5,0,8,7,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23338 : Forces 13 101 9 [1,2,0,0,5,0,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step52152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52153⟩, step52154⟩, True.intro⟩, step52155⟩, True.intro⟩, True.intro⟩, step52156⟩, True.intro⟩, step52157⟩, True.intro⟩
  decide +kernel

theorem step23339 : Forces 13 101 9 [1,2,0,0,5,0,0,7,8,6,0,4] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52158 : Forces 13 101 10 [1,2,0,0,5,0,0,7,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step52159 : Forces 13 101 10 [1,2,9,0,5,0,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52160 : Forces 13 101 10 [1,2,0,9,5,0,0,7,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step52161 : Forces 13 101 10 [1,2,0,0,5,9,0,7,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step103167 : Forces 13 101 11 [1,2,0,0,5,0,9,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103168 : Forces 13 101 11 [1,2,10,0,5,0,9,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168963 : Forces 13 101 12 [1,2,0,10,5,0,9,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168964 : Forces 13 101 12 [1,2,11,10,5,0,9,7,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step168965 : Forces 13 101 12 [1,2,0,10,5,11,9,7,0,6,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step168966 : Forces 13 101 12 [1,2,0,10,5,0,9,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103169 : Forces 13 101 11 [1,2,0,10,5,0,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step168963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168964⟩, True.intro⟩, True.intro⟩, step168965⟩, True.intro⟩, True.intro⟩, step168966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168967 : Forces 13 101 12 [1,2,0,0,5,10,9,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step168968 : Forces 13 101 12 [1,2,11,0,5,10,9,7,0,6,8,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step168969 : Forces 13 101 12 [1,2,0,11,5,10,9,7,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step168970 : Forces 13 101 12 [1,2,0,0,5,10,9,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103170 : Forces 13 101 11 [1,2,0,0,5,10,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step168967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168968⟩, step168969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103171 : Forces 13 101 11 [1,2,0,0,5,0,9,7,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step52162 : Forces 13 101 10 [1,2,0,0,5,0,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step103167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103168⟩, step103169⟩, True.intro⟩, step103170⟩, True.intro⟩, True.intro⟩, step103171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52163 : Forces 13 101 10 [1,2,0,0,5,0,0,7,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step23340 : Forces 13 101 9 [1,2,0,0,5,0,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step52158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52159⟩, step52160⟩, True.intro⟩, step52161⟩, step52162⟩, True.intro⟩, step52163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10762 : Forces 13 101 8 [1,2,0,0,5,0,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step23334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23335⟩, step23336⟩, True.intro⟩, step23337⟩, step23338⟩, True.intro⟩, step23339⟩, True.intro⟩, step23340⟩, True.intro⟩
  decide +kernel

theorem step23341 : Forces 13 101 9 [1,2,0,0,5,0,0,0,7,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23342 : Forces 13 101 9 [1,2,8,0,5,0,0,0,7,6,0,4] [] Required := by
  refine priced 10001 [(741,p 0x64c5a862d265544731468a41852082902),(370,p 0x64c5a862d25513c731468a41852082902),(1852,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step23343 : Forces 13 101 9 [1,2,0,8,5,0,0,0,7,6,0,4] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step23344 : Forces 13 101 9 [1,2,0,0,5,8,0,0,7,6,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step52164 : Forces 13 101 10 [1,2,0,0,5,0,8,0,7,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52165 : Forces 13 101 10 [1,2,9,0,5,0,8,0,7,6,0,4] [] Required := by
  refine priced 10000 [(222,p 0x3262d431692e520e4c831468a41852082902),(889,p 0x3262d431692a520e44731468a41852082902),(1333,p 0x62d621081a318a),(223,p 0x18b588420318c)] ?_
  decide +kernel

theorem step52166 : Forces 13 101 10 [1,2,0,9,5,0,8,0,7,6,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step103172 : Forces 13 101 11 [1,2,0,0,5,9,8,0,7,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step103173 : Forces 13 101 11 [1,2,10,0,5,9,8,0,7,6,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step103174 : Forces 13 101 11 [1,2,0,10,5,9,8,0,7,6,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103175 : Forces 13 101 11 [1,2,0,0,5,9,8,10,7,6,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step103176 : Forces 13 101 11 [1,2,0,0,5,9,8,0,7,6,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step52167 : Forces 13 101 10 [1,2,0,0,5,9,8,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step103172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103173⟩, step103174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103175⟩, True.intro⟩, True.intro⟩, step103176⟩, True.intro⟩
  decide +kernel

theorem step52168 : Forces 13 101 10 [1,2,0,0,5,0,8,9,7,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step52169 : Forces 13 101 10 [1,2,0,0,5,0,8,0,7,6,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step23345 : Forces 13 101 9 [1,2,0,0,5,0,8,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step52164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52165⟩, step52166⟩, True.intro⟩, step52167⟩, True.intro⟩, step52168⟩, True.intro⟩, True.intro⟩, step52169⟩, True.intro⟩
  decide +kernel

theorem step23346 : Forces 13 101 9 [1,2,0,0,5,0,0,8,7,6,0,4] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step23347 : Forces 13 101 9 [1,2,0,0,5,0,0,0,7,6,8,4] [] Required := by
  refine priced 20 [(1,p 0xcaa88e628f2c518828c2),(2,p 0xaa278e628d24318818c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10763 : Forces 13 101 8 [1,2,0,0,5,0,0,0,7,6,0,4] [] Required := by
  refine splitGap ?_ step23341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23342⟩, step23343⟩, True.intro⟩, step23344⟩, step23345⟩, step23346⟩, True.intro⟩, True.intro⟩, step23347⟩, True.intro⟩
  decide +kernel

theorem step23348 : Forces 13 101 9 [1,2,0,0,5,0,0,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23349 : Forces 13 101 9 [1,2,8,0,5,0,0,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23350 : Forces 13 101 9 [1,2,0,8,5,0,0,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step23351 : Forces 13 101 9 [1,2,0,0,5,8,0,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step52170 : Forces 13 101 10 [1,2,0,0,5,0,8,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52171 : Forces 13 101 10 [1,2,9,0,5,0,8,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103177 : Forces 13 101 11 [1,2,0,9,5,0,8,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103178 : Forces 13 101 11 [1,2,10,9,5,0,8,0,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256473 : Forces 13 101 13 [1,2,0,9,5,10,8,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256474 : Forces 13 101 13 [1,2,12,9,5,10,8,0,0,6,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step444581 : Forces 13 101 17 [1,2,0,9,5,10,8,12,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444582 : Forces 13 101 17 [1,2,16,9,5,10,8,12,0,6,7,4] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step450883 : Forces 13 101 20 [1,2,0,9,5,10,8,12,16,6,7,4] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450884 : Forces 13 101 20 [1,2,19,9,5,10,8,12,16,6,7,4] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step450501 : Forces 13 101 19 [1,2,0,9,5,10,8,12,16,6,7,4] [] Required := by
  refine splitGap ?_ step450883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449284 : Forces 13 101 18 [1,2,0,9,5,10,8,12,16,6,7,4] [] Required := by
  refine advance 5 7 ?_ step450501
  decide +kernel

theorem step444583 : Forces 13 101 17 [1,2,0,9,5,10,8,12,16,6,7,4] [] Required := by
  refine advance 9 12 ?_ step449284
  decide +kernel

theorem step432462 : Forces 13 101 16 [1,2,0,9,5,10,8,12,0,6,7,4] [] Required := by
  refine splitGap ?_ step444581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404541 : Forces 13 101 15 [1,2,0,9,5,10,8,12,0,6,7,4] [] Required := by
  refine advance 4 6 ?_ step432462
  decide +kernel

theorem step350357 : Forces 13 101 14 [1,2,0,9,5,10,8,12,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step404541
  decide +kernel

theorem step256475 : Forces 13 101 13 [1,2,0,9,5,10,8,12,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350357
  decide +kernel

theorem step256476 : Forces 13 101 13 [1,2,0,9,5,10,8,0,12,6,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168971 : Forces 13 101 12 [1,2,0,9,5,10,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step256473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256475⟩, step256476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103179 : Forces 13 101 11 [1,2,0,9,5,10,8,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168971
  decide +kernel

theorem step256477 : Forces 13 101 13 [1,2,0,9,5,0,8,10,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256478 : Forces 13 101 13 [1,2,12,9,5,0,8,10,0,6,7,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step256479 : Forces 13 101 13 [1,2,0,9,5,12,8,10,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256480 : Forces 13 101 13 [1,2,0,9,5,0,8,10,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168972 : Forces 13 101 12 [1,2,0,9,5,0,8,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step256477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256478⟩, True.intro⟩, True.intro⟩, step256479⟩, True.intro⟩, True.intro⟩, step256480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103180 : Forces 13 101 11 [1,2,0,9,5,0,8,10,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168972
  decide +kernel

theorem step256481 : Forces 13 101 13 [1,2,0,9,5,0,8,0,10,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256482 : Forces 13 101 13 [1,2,12,9,5,0,8,0,10,6,7,4] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step256483 : Forces 13 101 13 [1,2,0,9,5,12,8,0,10,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256484 : Forces 13 101 13 [1,2,0,9,5,0,8,12,10,6,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168973 : Forces 13 101 12 [1,2,0,9,5,0,8,0,10,6,7,4] [] Required := by
  refine splitGap ?_ step256481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256482⟩, True.intro⟩, True.intro⟩, step256483⟩, True.intro⟩, step256484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103181 : Forces 13 101 11 [1,2,0,9,5,0,8,0,10,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168973
  decide +kernel

theorem step52172 : Forces 13 101 10 [1,2,0,9,5,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step103177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103178⟩, True.intro⟩, True.intro⟩, step103179⟩, True.intro⟩, step103180⟩, step103181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52173 : Forces 13 101 10 [1,2,0,0,5,9,8,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step52174 : Forces 13 101 10 [1,2,0,0,5,0,8,9,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step103182 : Forces 13 101 11 [1,2,0,0,5,0,8,0,9,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103183 : Forces 13 101 11 [1,2,10,0,5,0,8,0,9,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step103184 : Forces 13 101 11 [1,2,0,10,5,0,8,0,9,6,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step103185 : Forces 13 101 11 [1,2,0,0,5,10,8,0,9,6,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step103186 : Forces 13 101 11 [1,2,0,0,5,0,8,10,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step52175 : Forces 13 101 10 [1,2,0,0,5,0,8,0,9,6,7,4] [] Required := by
  refine splitGap ?_ step103182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103183⟩, step103184⟩, True.intro⟩, step103185⟩, True.intro⟩, step103186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23352 : Forces 13 101 9 [1,2,0,0,5,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step52170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52171⟩, step52172⟩, True.intro⟩, step52173⟩, True.intro⟩, step52174⟩, step52175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52176 : Forces 13 101 10 [1,2,0,0,5,0,0,8,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step52177 : Forces 13 101 10 [1,2,9,0,5,0,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103187 : Forces 13 101 11 [1,2,0,9,5,0,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step103188 : Forces 13 101 11 [1,2,10,9,5,0,0,8,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256485 : Forces 13 101 13 [1,2,0,9,5,10,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256486 : Forces 13 101 13 [1,2,12,9,5,10,0,8,0,6,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step444584 : Forces 13 101 17 [1,2,0,9,5,10,12,8,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444585 : Forces 13 101 17 [1,2,16,9,5,10,12,8,0,6,7,4] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step444586 : Forces 13 101 17 [1,2,0,9,5,10,12,8,16,6,7,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step432463 : Forces 13 101 16 [1,2,0,9,5,10,12,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step444584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404542 : Forces 13 101 15 [1,2,0,9,5,10,12,8,0,6,7,4] [] Required := by
  refine advance 4 6 ?_ step432463
  decide +kernel

theorem step350358 : Forces 13 101 14 [1,2,0,9,5,10,12,8,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step404542
  decide +kernel

theorem step256487 : Forces 13 101 13 [1,2,0,9,5,10,12,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350358
  decide +kernel

theorem step256488 : Forces 13 101 13 [1,2,0,9,5,10,0,8,12,6,7,4] [] Required := by
  refine priced 9 [(1,p 0xa90730839439c82c518828c2)] ?_
  decide +kernel

theorem step168974 : Forces 13 101 12 [1,2,0,9,5,10,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256487⟩, True.intro⟩, step256488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103189 : Forces 13 101 11 [1,2,0,9,5,10,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168974
  decide +kernel

theorem step256489 : Forces 13 101 13 [1,2,0,9,5,0,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256490 : Forces 13 101 13 [1,2,12,9,5,0,10,8,0,6,7,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step256491 : Forces 13 101 13 [1,2,0,9,5,12,10,8,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step256492 : Forces 13 101 13 [1,2,0,9,5,0,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168975 : Forces 13 101 12 [1,2,0,9,5,0,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256490⟩, True.intro⟩, True.intro⟩, step256491⟩, True.intro⟩, True.intro⟩, step256492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103190 : Forces 13 101 11 [1,2,0,9,5,0,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168975
  decide +kernel

theorem step103191 : Forces 13 101 11 [1,2,0,9,5,0,0,8,10,6,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1544831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x79a318a)] ?_
  decide +kernel

theorem step52178 : Forces 13 101 10 [1,2,0,9,5,0,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step103187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103188⟩, True.intro⟩, True.intro⟩, step103189⟩, step103190⟩, True.intro⟩, step103191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103192 : Forces 13 101 11 [1,2,0,0,5,9,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103193 : Forces 13 101 11 [1,2,10,0,5,9,0,8,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step256493 : Forces 13 101 13 [1,2,0,10,5,9,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256494 : Forces 13 101 13 [1,2,12,10,5,9,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step444587 : Forces 13 101 17 [1,2,0,10,5,9,12,8,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444588 : Forces 13 101 17 [1,2,16,10,5,9,12,8,0,6,7,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step444589 : Forces 13 101 17 [1,2,0,10,5,9,12,8,16,6,7,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step432464 : Forces 13 101 16 [1,2,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step444587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404543 : Forces 13 101 15 [1,2,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step432464
  decide +kernel

theorem step350359 : Forces 13 101 14 [1,2,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine advance 4 6 ?_ step404543
  decide +kernel

theorem step256495 : Forces 13 101 13 [1,2,0,10,5,9,12,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350359
  decide +kernel

theorem step444590 : Forces 13 101 17 [1,2,0,10,5,9,0,8,12,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step444591 : Forces 13 101 17 [1,2,16,10,5,9,0,8,12,6,7,4] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step444592 : Forces 13 101 17 [1,2,0,10,5,9,16,8,12,6,7,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step432465 : Forces 13 101 16 [1,2,0,10,5,9,0,8,12,6,7,4] [] Required := by
  refine splitGap ?_ step444590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404544 : Forces 13 101 15 [1,2,0,10,5,9,0,8,12,6,7,4] [] Required := by
  refine advance 3 5 ?_ step432465
  decide +kernel

theorem step350360 : Forces 13 101 14 [1,2,0,10,5,9,0,8,12,6,7,4] [] Required := by
  refine advance 4 6 ?_ step404544
  decide +kernel

theorem step256496 : Forces 13 101 13 [1,2,0,10,5,9,0,8,12,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350360
  decide +kernel

theorem step168976 : Forces 13 101 12 [1,2,0,10,5,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256495⟩, True.intro⟩, step256496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103194 : Forces 13 101 11 [1,2,0,10,5,9,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168976
  decide +kernel

theorem step256497 : Forces 13 101 13 [1,2,0,0,5,9,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step256498 : Forces 13 101 13 [1,2,12,0,5,9,10,8,0,6,7,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256499 : Forces 13 101 13 [1,2,0,12,5,9,10,8,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256500 : Forces 13 101 13 [1,2,0,0,5,9,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168977 : Forces 13 101 12 [1,2,0,0,5,9,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256498⟩, step256499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103195 : Forces 13 101 11 [1,2,0,0,5,9,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168977
  decide +kernel

theorem step103196 : Forces 13 101 11 [1,2,0,0,5,9,0,8,10,6,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x88e730d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x739c2108)] ?_
  decide +kernel

theorem step52179 : Forces 13 101 10 [1,2,0,0,5,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step103192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103193⟩, step103194⟩, True.intro⟩, True.intro⟩, step103195⟩, True.intro⟩, step103196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52180 : Forces 13 101 10 [1,2,0,0,5,0,9,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step52181 : Forces 13 101 10 [1,2,0,0,5,0,0,8,9,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23353 : Forces 13 101 9 [1,2,0,0,5,0,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step52176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52177⟩, step52178⟩, True.intro⟩, step52179⟩, step52180⟩, True.intro⟩, step52181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23354 : Forces 13 101 9 [1,2,0,0,5,0,0,0,8,6,7,4] [] Required := by
  refine priced 20 [(1,p 0xcaa88e628f2c518828c2),(2,p 0xaa278e628d24318818c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10764 : Forces 13 101 8 [1,2,0,0,5,0,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step23348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23349⟩, step23350⟩, True.intro⟩, step23351⟩, step23352⟩, step23353⟩, step23354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4309 : Forces 13 101 7 [1,2,0,0,5,0,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step10757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10758⟩, step10759⟩, True.intro⟩, step10760⟩, step10761⟩, step10762⟩, step10763⟩, True.intro⟩, step10764⟩, True.intro⟩
  decide +kernel

theorem step10765 : Forces 13 101 8 [1,2,0,0,5,0,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10766 : Forces 13 101 8 [1,2,7,0,5,0,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step10767 : Forces 13 101 8 [1,2,0,7,5,0,0,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

end Pure13L101

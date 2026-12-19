import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64043 : Forces 13 101 10 [1,7,0,0,5,0,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step118132 : Forces 13 101 11 [1,7,9,0,5,0,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step118133 : Forces 13 101 11 [1,7,9,10,5,0,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step188265 : Forces 13 101 12 [1,7,9,0,5,10,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188266 : Forces 13 101 12 [1,7,9,11,5,10,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step276015 : Forces 13 101 13 [1,7,9,0,5,10,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276016 : Forces 13 101 13 [1,7,9,12,5,10,11,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step276017 : Forces 13 101 13 [1,7,9,0,5,10,11,12,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step276018 : Forces 13 101 13 [1,7,9,0,5,10,11,0,3,12,2,4] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step188267 : Forces 13 101 12 [1,7,9,0,5,10,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276017⟩, True.intro⟩, step276018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276019 : Forces 13 101 13 [1,7,9,0,5,10,0,11,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276020 : Forces 13 101 13 [1,7,9,12,5,10,0,11,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step361484 : Forces 13 101 14 [1,7,9,0,5,10,12,11,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361485 : Forces 13 101 14 [1,7,9,13,5,10,12,11,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step361486 : Forces 13 101 14 [1,7,9,0,5,10,12,11,3,13,2,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step276021 : Forces 13 101 13 [1,7,9,0,5,10,12,11,3,0,2,4] [] Required := by
  refine splitGap ?_ step361484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276022 : Forces 13 101 13 [1,7,9,0,5,10,0,11,3,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step188268 : Forces 13 101 12 [1,7,9,0,5,10,0,11,3,0,2,4] [] Required := by
  refine splitGap ?_ step276019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276020⟩, True.intro⟩, True.intro⟩, step276021⟩, True.intro⟩, True.intro⟩, step276022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188269 : Forces 13 101 12 [1,7,9,0,5,10,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118134 : Forces 13 101 11 [1,7,9,0,5,10,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188266⟩, True.intro⟩, True.intro⟩, step188267⟩, step188268⟩, True.intro⟩, step188269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188270 : Forces 13 101 12 [1,7,9,0,5,0,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188271 : Forces 13 101 12 [1,7,9,11,5,0,10,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step188272 : Forces 13 101 12 [1,7,9,0,5,11,10,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188273 : Forces 13 101 12 [1,7,9,0,5,0,10,11,3,0,2,4] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520628e4c931478c41852082902),(312,p 0xc98a48c520528e4c931478c41852082902),(313,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step188274 : Forces 13 101 12 [1,7,9,0,5,0,10,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118135 : Forces 13 101 11 [1,7,9,0,5,0,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188271⟩, True.intro⟩, step188272⟩, True.intro⟩, step188273⟩, True.intro⟩, step188274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118136 : Forces 13 101 11 [1,7,9,0,5,0,0,10,3,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x19314918a4194c931468c41852082902),(667,p 0x19314918a4134c931468c41852082902)] ?_
  decide +kernel

theorem step118137 : Forces 13 101 11 [1,7,9,0,5,0,0,0,3,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step64044 : Forces 13 101 10 [1,7,9,0,5,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118133⟩, True.intro⟩, step118134⟩, step118135⟩, step118136⟩, True.intro⟩, step118137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118138 : Forces 13 101 11 [1,7,0,9,5,0,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step118139 : Forces 13 101 11 [1,7,10,9,5,0,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step118140 : Forces 13 101 11 [1,7,0,9,5,10,0,0,3,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314932992730839439c834518828c2),(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a49344739839ca24318818c2)] ?_
  decide +kernel

theorem step188275 : Forces 13 101 12 [1,7,0,9,5,0,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step188276 : Forces 13 101 12 [1,7,11,9,5,0,10,0,3,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step276023 : Forces 13 101 13 [1,7,0,9,5,11,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276024 : Forces 13 101 13 [1,7,12,9,5,11,10,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step276025 : Forces 13 101 13 [1,7,0,9,5,11,10,12,3,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step276026 : Forces 13 101 13 [1,7,0,9,5,11,10,0,3,12,2,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step188277 : Forces 13 101 12 [1,7,0,9,5,11,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276025⟩, True.intro⟩, step276026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188278 : Forces 13 101 12 [1,7,0,9,5,0,10,11,3,0,2,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step188279 : Forces 13 101 12 [1,7,0,9,5,0,10,0,3,11,2,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step118141 : Forces 13 101 11 [1,7,0,9,5,0,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188276⟩, True.intro⟩, True.intro⟩, step188277⟩, True.intro⟩, step188278⟩, True.intro⟩, step188279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118142 : Forces 13 101 11 [1,7,0,9,5,0,0,10,3,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step118143 : Forces 13 101 11 [1,7,0,9,5,0,0,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step64045 : Forces 13 101 10 [1,7,0,9,5,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118139⟩, True.intro⟩, True.intro⟩, step118140⟩, step118141⟩, step118142⟩, True.intro⟩, step118143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118144 : Forces 13 101 11 [1,7,0,0,5,9,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step188280 : Forces 13 101 12 [1,7,10,0,5,9,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188281 : Forces 13 101 12 [1,7,10,11,5,9,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(435,p 0x19314932992730939439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step276027 : Forces 13 101 13 [1,7,10,0,5,9,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276028 : Forces 13 101 13 [1,7,10,12,5,9,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step361487 : Forces 13 101 14 [1,7,10,0,5,9,11,12,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361488 : Forces 13 101 14 [1,7,10,13,5,9,11,12,3,0,2,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step361489 : Forces 13 101 14 [1,7,10,0,5,9,11,12,3,13,2,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step276029 : Forces 13 101 13 [1,7,10,0,5,9,11,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step361487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276030 : Forces 13 101 13 [1,7,10,0,5,9,11,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188282 : Forces 13 101 12 [1,7,10,0,5,9,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276029⟩, True.intro⟩, step276030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188283 : Forces 13 101 12 [1,7,10,0,5,9,0,11,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188284 : Forces 13 101 12 [1,7,10,0,5,9,0,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118145 : Forces 13 101 11 [1,7,10,0,5,9,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188281⟩, True.intro⟩, True.intro⟩, step188282⟩, step188283⟩, True.intro⟩, step188284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118146 : Forces 13 101 11 [1,7,0,10,5,9,0,0,3,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730839439c834518828c2),(417,p 0xc98a4934c739839ca24318818c2)] ?_
  decide +kernel

theorem step188285 : Forces 13 101 12 [1,7,0,0,5,9,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step188286 : Forces 13 101 12 [1,7,11,0,5,9,10,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276031 : Forces 13 101 13 [1,7,0,11,5,9,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276032 : Forces 13 101 13 [1,7,12,11,5,9,10,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step276033 : Forces 13 101 13 [1,7,0,11,5,9,10,12,3,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step276034 : Forces 13 101 13 [1,7,0,11,5,9,10,0,3,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step188287 : Forces 13 101 12 [1,7,0,11,5,9,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276033⟩, True.intro⟩, step276034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188288 : Forces 13 101 12 [1,7,0,0,5,9,10,11,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step188289 : Forces 13 101 12 [1,7,0,0,5,9,10,0,3,11,2,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step118147 : Forces 13 101 11 [1,7,0,0,5,9,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188286⟩, step188287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188288⟩, True.intro⟩, step188289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118148 : Forces 13 101 11 [1,7,0,0,5,9,0,10,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step118149 : Forces 13 101 11 [1,7,0,0,5,9,0,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step64046 : Forces 13 101 10 [1,7,0,0,5,9,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118145⟩, step118146⟩, True.intro⟩, True.intro⟩, step118147⟩, step118148⟩, True.intro⟩, step118149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118150 : Forces 13 101 11 [1,7,0,0,5,0,9,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step188290 : Forces 13 101 12 [1,7,10,0,5,0,9,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188291 : Forces 13 101 12 [1,7,10,11,5,0,9,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step276035 : Forces 13 101 13 [1,7,10,0,5,11,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276036 : Forces 13 101 13 [1,7,10,12,5,11,9,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step276037 : Forces 13 101 13 [1,7,10,0,5,11,9,12,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step276038 : Forces 13 101 13 [1,7,10,0,5,11,9,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step188292 : Forces 13 101 12 [1,7,10,0,5,11,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276037⟩, True.intro⟩, step276038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188293 : Forces 13 101 12 [1,7,10,0,5,0,9,11,3,0,2,4] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520628e4c931478c41852082902),(312,p 0xc98a48c520528e4c931478c41852082902),(313,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step188294 : Forces 13 101 12 [1,7,10,0,5,0,9,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118151 : Forces 13 101 11 [1,7,10,0,5,0,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188291⟩, True.intro⟩, step188292⟩, True.intro⟩, step188293⟩, True.intro⟩, step188294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188295 : Forces 13 101 12 [1,7,0,10,5,0,9,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step188296 : Forces 13 101 12 [1,7,11,10,5,0,9,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step276039 : Forces 13 101 13 [1,7,0,10,5,11,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276040 : Forces 13 101 13 [1,7,12,10,5,11,9,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step276041 : Forces 13 101 13 [1,7,0,10,5,11,9,12,3,0,2,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step276042 : Forces 13 101 13 [1,7,0,10,5,11,9,0,3,12,2,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step188297 : Forces 13 101 12 [1,7,0,10,5,11,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276041⟩, True.intro⟩, step276042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188298 : Forces 13 101 12 [1,7,0,10,5,0,9,11,3,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step188299 : Forces 13 101 12 [1,7,0,10,5,0,9,0,3,11,2,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step118152 : Forces 13 101 11 [1,7,0,10,5,0,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188296⟩, True.intro⟩, True.intro⟩, step188297⟩, True.intro⟩, step188298⟩, True.intro⟩, step188299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188300 : Forces 13 101 12 [1,7,0,0,5,10,9,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step188301 : Forces 13 101 12 [1,7,11,0,5,10,9,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step276043 : Forces 13 101 13 [1,7,0,11,5,10,9,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step276044 : Forces 13 101 13 [1,7,12,11,5,10,9,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step276045 : Forces 13 101 13 [1,7,0,11,5,10,9,12,3,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step276046 : Forces 13 101 13 [1,7,0,11,5,10,9,0,3,12,2,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step188302 : Forces 13 101 12 [1,7,0,11,5,10,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276045⟩, True.intro⟩, step276046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188303 : Forces 13 101 12 [1,7,0,0,5,10,9,11,3,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x326292314816a38f2c518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step188304 : Forces 13 101 12 [1,7,0,0,5,10,9,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x324a0e250610828f34518828c2),(1,p 0x990838d1c318818c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step118153 : Forces 13 101 11 [1,7,0,0,5,10,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188301⟩, step188302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188303⟩, True.intro⟩, step188304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118154 : Forces 13 101 11 [1,7,0,0,5,0,9,10,3,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step118155 : Forces 13 101 11 [1,7,0,0,5,0,9,0,3,10,2,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step64047 : Forces 13 101 10 [1,7,0,0,5,0,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118151⟩, step118152⟩, True.intro⟩, step118153⟩, True.intro⟩, step118154⟩, True.intro⟩, step118155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64048 : Forces 13 101 10 [1,7,0,0,5,0,0,9,3,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step64049 : Forces 13 101 10 [1,7,0,0,5,0,0,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step30227 : Forces 13 101 9 [1,7,0,0,5,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64044⟩, step64045⟩, True.intro⟩, step64046⟩, step64047⟩, step64048⟩, True.intro⟩, step64049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13918 : Forces 13 101 8 [1,7,0,0,5,0,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30227
  decide +kernel

theorem step30228 : Forces 13 101 9 [1,0,7,0,5,0,0,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step118156 : Forces 13 101 11 [1,8,7,0,5,0,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step118157 : Forces 13 101 11 [1,8,7,10,5,0,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step118158 : Forces 13 101 11 [1,8,7,0,5,10,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step188305 : Forces 13 101 12 [1,8,7,0,5,0,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188306 : Forces 13 101 12 [1,8,7,11,5,0,10,0,3,0,2,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step188307 : Forces 13 101 12 [1,8,7,0,5,11,10,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step188308 : Forces 13 101 12 [1,8,7,0,5,0,10,11,3,0,2,4] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520628e4c931478c41852082902),(312,p 0xc98a48c520528e4c931478c41852082902),(313,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step188309 : Forces 13 101 12 [1,8,7,0,5,0,10,0,3,11,2,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step118159 : Forces 13 101 11 [1,8,7,0,5,0,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188306⟩, True.intro⟩, step188307⟩, True.intro⟩, step188308⟩, True.intro⟩, step188309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118160 : Forces 13 101 11 [1,8,7,0,5,0,0,10,3,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x19314918a4194c931468c41852082902),(667,p 0x19314918a4134c931468c41852082902)] ?_
  decide +kernel

theorem step118161 : Forces 13 101 11 [1,8,7,0,5,0,0,0,3,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step64050 : Forces 13 101 10 [1,8,7,0,5,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118157⟩, True.intro⟩, step118158⟩, step118159⟩, step118160⟩, True.intro⟩, step118161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30229 : Forces 13 101 9 [1,8,7,0,5,0,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64050
  decide +kernel

theorem step30230 : Forces 13 101 9 [1,0,7,8,5,0,0,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step64051 : Forces 13 101 10 [1,0,7,0,5,8,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step188310 : Forces 13 101 12 [1,9,7,0,5,8,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188311 : Forces 13 101 12 [1,9,7,11,5,8,0,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step276047 : Forces 13 101 13 [1,9,7,0,5,8,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276048 : Forces 13 101 13 [1,9,7,12,5,8,11,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step276049 : Forces 13 101 13 [1,9,7,0,5,8,11,12,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step276050 : Forces 13 101 13 [1,9,7,0,5,8,11,0,3,12,2,4] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step188312 : Forces 13 101 12 [1,9,7,0,5,8,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276049⟩, True.intro⟩, step276050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188313 : Forces 13 101 12 [1,9,7,0,5,8,0,11,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188314 : Forces 13 101 12 [1,9,7,0,5,8,0,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118162 : Forces 13 101 11 [1,9,7,0,5,8,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188311⟩, True.intro⟩, True.intro⟩, step188312⟩, step188313⟩, True.intro⟩, step188314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64052 : Forces 13 101 10 [1,9,7,0,5,8,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118162
  decide +kernel

theorem step64053 : Forces 13 101 10 [1,0,7,9,5,8,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step64054 : Forces 13 101 10 [1,0,7,0,5,8,9,0,3,0,2,4] [] Required := by
  refine priced 51 [(1,p 0x193149325a0e250612828f1c831a3082),(2,p 0x193149325a0e250612828f1883162882),(3,p 0x64c524992838d14830e1882)] ?_
  decide +kernel

theorem step64055 : Forces 13 101 10 [1,0,7,0,5,8,0,9,3,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step64056 : Forces 13 101 10 [1,0,7,0,5,8,0,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f1483162882),(1,p 0x4d320e60e728d1083122082),(1,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step30231 : Forces 13 101 9 [1,0,7,0,5,8,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64052⟩, True.intro⟩, step64053⟩, True.intro⟩, True.intro⟩, step64054⟩, step64055⟩, True.intro⟩, step64056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64057 : Forces 13 101 10 [1,0,7,0,5,0,8,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188315 : Forces 13 101 12 [1,9,7,0,5,0,8,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188316 : Forces 13 101 12 [1,9,7,11,5,0,8,0,3,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step188317 : Forces 13 101 12 [1,9,7,0,5,11,8,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step188318 : Forces 13 101 12 [1,9,7,0,5,0,8,11,3,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step188319 : Forces 13 101 12 [1,9,7,0,5,0,8,0,3,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118163 : Forces 13 101 11 [1,9,7,0,5,0,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188316⟩, True.intro⟩, step188317⟩, True.intro⟩, step188318⟩, True.intro⟩, step188319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64058 : Forces 13 101 10 [1,9,7,0,5,0,8,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118163
  decide +kernel

theorem step64059 : Forces 13 101 10 [1,0,7,9,5,0,8,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step64060 : Forces 13 101 10 [1,0,7,0,5,9,8,0,3,0,2,4] [] Required := by
  refine priced 51 [(1,p 0x193149325a0e250612828f1c831a3082),(2,p 0x193149325a0e250612828f1883162882),(3,p 0x64c524992838d14830e1882)] ?_
  decide +kernel

theorem step64061 : Forces 13 101 10 [1,0,7,0,5,0,8,9,3,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step64062 : Forces 13 101 10 [1,0,7,0,5,0,8,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f1483162882),(1,p 0x4c941c88e628d1083122082),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step30232 : Forces 13 101 9 [1,0,7,0,5,0,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64058⟩, True.intro⟩, step64059⟩, True.intro⟩, step64060⟩, True.intro⟩, step64061⟩, True.intro⟩, step64062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30233 : Forces 13 101 9 [1,0,7,0,5,0,0,8,3,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step30234 : Forces 13 101 9 [1,0,7,0,5,0,0,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xca6990628f1483162882),(1,p 0x9a688e628d1083122082),(1,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step13919 : Forces 13 101 8 [1,0,7,0,5,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30229⟩, True.intro⟩, step30230⟩, True.intro⟩, step30231⟩, step30232⟩, step30233⟩, True.intro⟩, step30234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13920 : Forces 13 101 8 [1,0,0,7,5,0,0,0,3,0,2,4] [] Required := by
  refine priced 10000 [(75,p 0x64c524ca699062873106962882),(821,p 0x64c524ca699062873105962882),(74,p 0x64c524ba688e62873105962882),(37,p 0x64c5249a678e62873105922082),(187,p 0x64c52499e78e628631058e1882),(93,p 0x3cd18c50a1082),(541,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30235 : Forces 13 101 9 [1,0,0,0,5,7,0,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step118164 : Forces 13 101 11 [1,8,0,0,5,7,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step188320 : Forces 13 101 12 [1,8,10,0,5,7,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188321 : Forces 13 101 12 [1,8,10,11,5,7,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step188322 : Forces 13 101 12 [1,8,10,0,5,7,11,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step188323 : Forces 13 101 12 [1,8,10,0,5,7,0,11,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188324 : Forces 13 101 12 [1,8,10,0,5,7,0,0,3,11,2,4] [] Required := by
  refine priced 16 [(1,p 0x32992730839478c41852082902),(1,p 0x2688e73073943108),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step118165 : Forces 13 101 11 [1,8,10,0,5,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188321⟩, True.intro⟩, True.intro⟩, step188322⟩, step188323⟩, True.intro⟩, step188324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118166 : Forces 13 101 11 [1,8,0,10,5,7,0,0,3,0,2,4] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730839439c834518828c2),(417,p 0xc98a4934c739839ca24318818c2)] ?_
  decide +kernel

theorem step188325 : Forces 13 101 12 [1,8,0,0,5,7,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step361490 : Forces 13 101 14 [1,8,11,0,5,7,10,0,3,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361491 : Forces 13 101 14 [1,8,11,13,5,7,10,0,3,0,2,4] [] Required := by
  refine priced 10002 [(247,p 0x64c524c9883894184a0a),(370,p 0x64c524c9283894184a0a),(618,p 0x193149264a0e)] ?_
  decide +kernel

theorem step361492 : Forces 13 101 14 [1,8,11,0,5,7,10,13,3,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c78c41852082902)] ?_
  decide +kernel

theorem step361493 : Forces 13 101 14 [1,8,11,0,5,7,10,0,3,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step276051 : Forces 13 101 13 [1,8,11,0,5,7,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step361490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361492⟩, True.intro⟩, step361493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188326 : Forces 13 101 12 [1,8,11,0,5,7,10,0,3,0,2,4] [] Required := by
  refine advance 4 6 ?_ step276051
  decide +kernel

theorem step188327 : Forces 13 101 12 [1,8,0,11,5,7,10,0,3,0,2,4] [] Required := by
  refine priced 10001 [(727,p 0x64c524c9283894184a0a34518828c2),(91,p 0x3262925c941c420c34518828c2),(455,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step188328 : Forces 13 101 12 [1,8,0,0,5,7,10,11,3,0,2,4] [] Required := by
  refine priced 10000 [(278,p 0x19314918a40f34518828c2),(278,p 0x19314918a40f34418820c2),(555,p 0x19314918a40d34418820c2)] ?_
  decide +kernel

theorem step188329 : Forces 13 101 12 [1,8,0,0,5,7,10,0,3,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step118167 : Forces 13 101 11 [1,8,0,0,5,7,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188326⟩, step188327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188328⟩, True.intro⟩, step188329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118168 : Forces 13 101 11 [1,8,0,0,5,7,0,10,3,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step118169 : Forces 13 101 11 [1,8,0,0,5,7,0,0,3,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step64063 : Forces 13 101 10 [1,8,0,0,5,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118165⟩, step118166⟩, True.intro⟩, True.intro⟩, step118167⟩, step118168⟩, True.intro⟩, step118169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30236 : Forces 13 101 9 [1,8,0,0,5,7,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64063
  decide +kernel

theorem step30237 : Forces 13 101 9 [1,0,8,0,5,7,0,0,3,0,2,4] [] Required := by
  refine priced 9999 [(769,p 0x32629265324e612728f1883162882),(513,p 0x3262924d11ce60e728b10830e1882),(256,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30238 : Forces 13 101 9 [1,0,0,8,5,7,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(247,p 0x32629265924e612728739069a3082),(123,p 0x32629265324e612728739069a3082),(247,p 0x32629265324e61272873906962882),(618,p 0x1931492698e730739458e1882)] ?_
  decide +kernel

theorem step30239 : Forces 13 101 9 [1,0,0,0,5,7,8,0,3,0,2,4] [] Required := by
  refine priced 10001 [(667,p 0x32629264941c4a0c25051e6962882),(666,p 0xc98a49325071a48e1882),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step30240 : Forces 13 101 9 [1,0,0,0,5,7,0,8,3,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step30241 : Forces 13 101 9 [1,0,0,0,5,7,0,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc20e51e5962882),(1,p 0x9a641cc1ce51a4922082),(1,p 0x4d11ce61638e1882)] ?_
  decide +kernel

theorem step13921 : Forces 13 101 8 [1,0,0,0,5,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30236⟩, step30237⟩, step30238⟩, True.intro⟩, True.intro⟩, step30239⟩, step30240⟩, True.intro⟩, step30241⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

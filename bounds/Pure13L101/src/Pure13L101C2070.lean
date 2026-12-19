import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97754 : Forces 13 101 10 [4,1,0,0,7,0,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step97755 : Forces 13 101 10 [4,1,9,0,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x3262926534c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step97756 : Forces 13 101 10 [4,1,0,9,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x3262926534c731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step163710 : Forces 13 101 11 [4,1,0,0,7,9,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step347599 : Forces 13 101 13 [4,1,10,0,7,9,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step347600 : Forces 13 101 13 [4,1,10,12,7,9,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step403081 : Forces 13 101 14 [4,1,10,0,7,9,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403082 : Forces 13 101 14 [4,1,10,13,7,9,12,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step403083 : Forces 13 101 14 [4,1,10,0,7,9,12,13,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step403084 : Forces 13 101 14 [4,1,10,0,7,9,12,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step347601 : Forces 13 101 13 [4,1,10,0,7,9,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403083⟩, True.intro⟩, step403084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347602 : Forces 13 101 13 [4,1,10,0,7,9,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347603 : Forces 13 101 13 [4,1,10,0,7,9,0,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250759 : Forces 13 101 12 [4,1,10,0,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347600⟩, True.intro⟩, True.intro⟩, step347601⟩, step347602⟩, True.intro⟩, step347603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163711 : Forces 13 101 11 [4,1,10,0,7,9,0,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250759
  decide +kernel

theorem step250760 : Forces 13 101 12 [4,1,0,10,7,9,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step250761 : Forces 13 101 12 [4,1,11,10,7,9,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step347604 : Forces 13 101 13 [4,1,0,10,7,9,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347605 : Forces 13 101 13 [4,1,12,10,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step347606 : Forces 13 101 13 [4,1,0,10,7,9,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step347607 : Forces 13 101 13 [4,1,0,10,7,9,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step250762 : Forces 13 101 12 [4,1,0,10,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347606⟩, True.intro⟩, step347607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250763 : Forces 13 101 12 [4,1,0,10,7,9,0,11,3,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250764 : Forces 13 101 12 [4,1,0,10,7,9,0,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163712 : Forces 13 101 11 [4,1,0,10,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250762⟩, step250763⟩, True.intro⟩, step250764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250765 : Forces 13 101 12 [4,1,0,0,7,9,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250766 : Forces 13 101 12 [4,1,11,0,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step347608 : Forces 13 101 13 [4,1,0,11,7,9,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347609 : Forces 13 101 13 [4,1,12,11,7,9,10,0,3,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step347610 : Forces 13 101 13 [4,1,0,11,7,9,10,12,3,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347611 : Forces 13 101 13 [4,1,0,11,7,9,10,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step250767 : Forces 13 101 12 [4,1,0,11,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347610⟩, True.intro⟩, step347611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250768 : Forces 13 101 12 [4,1,0,0,7,9,10,11,3,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step250769 : Forces 13 101 12 [4,1,0,0,7,9,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163713 : Forces 13 101 11 [4,1,0,0,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250766⟩, step250767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250768⟩, True.intro⟩, step250769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163714 : Forces 13 101 11 [4,1,0,0,7,9,0,10,3,0,6,2] [] Required := by
  refine priced 10002 [(227,p 0x19314918a41524e612728f34618828c2),(455,p 0x19314918a41524e612728d2c518828c2),(341,p 0x19314918a41324e610728d2c518828c2),(113,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step163715 : Forces 13 101 11 [4,1,0,0,7,9,0,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step97757 : Forces 13 101 10 [4,1,0,0,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163711⟩, step163712⟩, True.intro⟩, True.intro⟩, step163713⟩, step163714⟩, True.intro⟩, step163715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163716 : Forces 13 101 11 [4,1,0,0,7,0,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347612 : Forces 13 101 13 [4,1,10,0,7,0,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347613 : Forces 13 101 13 [4,1,10,12,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step403085 : Forces 13 101 14 [4,1,10,0,7,12,9,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403086 : Forces 13 101 14 [4,1,10,13,7,12,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step431705 : Forces 13 101 15 [4,1,10,0,7,12,9,13,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431706 : Forces 13 101 15 [4,1,10,14,7,12,9,13,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step431707 : Forces 13 101 15 [4,1,10,0,7,12,9,13,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step403087 : Forces 13 101 14 [4,1,10,0,7,12,9,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step431705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403088 : Forces 13 101 14 [4,1,10,0,7,12,9,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step347614 : Forces 13 101 13 [4,1,10,0,7,12,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403087⟩, True.intro⟩, step403088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347615 : Forces 13 101 13 [4,1,10,0,7,0,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347616 : Forces 13 101 13 [4,1,10,0,7,0,9,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250770 : Forces 13 101 12 [4,1,10,0,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347613⟩, True.intro⟩, step347614⟩, True.intro⟩, step347615⟩, True.intro⟩, step347616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163717 : Forces 13 101 11 [4,1,10,0,7,0,9,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250770
  decide +kernel

theorem step250771 : Forces 13 101 12 [4,1,0,10,7,0,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250772 : Forces 13 101 12 [4,1,11,10,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step347617 : Forces 13 101 13 [4,1,0,10,7,11,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347618 : Forces 13 101 13 [4,1,12,10,7,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step347619 : Forces 13 101 13 [4,1,0,10,7,11,9,12,3,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347620 : Forces 13 101 13 [4,1,0,10,7,11,9,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step250773 : Forces 13 101 12 [4,1,0,10,7,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347619⟩, True.intro⟩, step347620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250774 : Forces 13 101 12 [4,1,0,10,7,0,9,11,3,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250775 : Forces 13 101 12 [4,1,0,10,7,0,9,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163718 : Forces 13 101 11 [4,1,0,10,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250772⟩, True.intro⟩, True.intro⟩, step250773⟩, True.intro⟩, step250774⟩, True.intro⟩, step250775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250776 : Forces 13 101 12 [4,1,0,0,7,10,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403089 : Forces 13 101 14 [4,1,11,0,7,10,9,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403090 : Forces 13 101 14 [4,1,11,13,7,10,9,0,3,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step403091 : Forces 13 101 14 [4,1,11,0,7,10,9,13,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step403092 : Forces 13 101 14 [4,1,11,0,7,10,9,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step347621 : Forces 13 101 13 [4,1,11,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403091⟩, True.intro⟩, step403092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250777 : Forces 13 101 12 [4,1,11,0,7,10,9,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step347621
  decide +kernel

theorem step347622 : Forces 13 101 13 [4,1,0,11,7,10,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347623 : Forces 13 101 13 [4,1,12,11,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step347624 : Forces 13 101 13 [4,1,0,11,7,10,9,12,3,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347625 : Forces 13 101 13 [4,1,0,11,7,10,9,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step250778 : Forces 13 101 12 [4,1,0,11,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347624⟩, True.intro⟩, step347625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250779 : Forces 13 101 12 [4,1,0,0,7,10,9,11,3,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step250780 : Forces 13 101 12 [4,1,0,0,7,10,9,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163719 : Forces 13 101 11 [4,1,0,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250777⟩, step250778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250779⟩, True.intro⟩, step250780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163720 : Forces 13 101 11 [4,1,0,0,7,0,9,10,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step163721 : Forces 13 101 11 [4,1,0,0,7,0,9,0,3,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97758 : Forces 13 101 10 [4,1,0,0,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163717⟩, step163718⟩, True.intro⟩, step163719⟩, True.intro⟩, step163720⟩, True.intro⟩, step163721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97759 : Forces 13 101 10 [4,1,0,0,7,0,0,9,3,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x32629231482a992628f34618828c2),(1,p 0x32629231482a992628f2c518828c2),(1,p 0x32629231482a992628d2c518828c2),(1,p 0x326292314826990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step97760 : Forces 13 101 10 [4,1,0,0,7,0,0,0,3,9,6,2] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47769 : Forces 13 101 9 [4,1,0,0,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step97754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97755⟩, step97756⟩, True.intro⟩, step97757⟩, step97758⟩, step97759⟩, True.intro⟩, step97760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20852 : Forces 13 101 8 [4,1,0,0,7,0,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47769
  decide +kernel

theorem step97761 : Forces 13 101 10 [4,1,0,0,0,7,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step250781 : Forces 13 101 12 [4,1,9,0,0,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step250782 : Forces 13 101 12 [4,1,9,11,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a992730f18a40a51852882942),(1,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step347626 : Forces 13 101 13 [4,1,9,0,11,7,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step347627 : Forces 13 101 13 [4,1,9,12,11,7,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step403093 : Forces 13 101 14 [4,1,9,0,11,7,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403094 : Forces 13 101 14 [4,1,9,13,11,7,12,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step444330 : Forces 13 101 16 [4,1,9,0,11,7,12,13,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444331 : Forces 13 101 16 [4,1,9,15,11,7,12,13,3,0,6,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step444332 : Forces 13 101 16 [4,1,9,0,11,7,12,13,3,15,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step431708 : Forces 13 101 15 [4,1,9,0,11,7,12,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step444330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403095 : Forces 13 101 14 [4,1,9,0,11,7,12,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step431708
  decide +kernel

theorem step403096 : Forces 13 101 14 [4,1,9,0,11,7,12,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step347628 : Forces 13 101 13 [4,1,9,0,11,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403095⟩, True.intro⟩, step403096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347629 : Forces 13 101 13 [4,1,9,0,11,7,0,12,3,0,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a48739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step347630 : Forces 13 101 13 [4,1,9,0,11,7,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step250783 : Forces 13 101 12 [4,1,9,0,11,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347627⟩, True.intro⟩, True.intro⟩, step347628⟩, step347629⟩, True.intro⟩, step347630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347631 : Forces 13 101 13 [4,1,9,0,0,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step347632 : Forces 13 101 13 [4,1,9,12,0,7,11,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x64c524a92838941878c520528c2944)] ?_
  decide +kernel

theorem step403097 : Forces 13 101 14 [4,1,9,0,12,7,11,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403098 : Forces 13 101 14 [4,1,9,13,12,7,11,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step444333 : Forces 13 101 16 [4,1,9,0,12,7,11,13,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444334 : Forces 13 101 16 [4,1,9,15,12,7,11,13,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step444335 : Forces 13 101 16 [4,1,9,0,12,7,11,13,3,15,6,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step431709 : Forces 13 101 15 [4,1,9,0,12,7,11,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step444333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403099 : Forces 13 101 14 [4,1,9,0,12,7,11,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step431709
  decide +kernel

theorem step403100 : Forces 13 101 14 [4,1,9,0,12,7,11,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step347633 : Forces 13 101 13 [4,1,9,0,12,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403099⟩, True.intro⟩, step403100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347634 : Forces 13 101 13 [4,1,9,0,0,7,11,12,3,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step347635 : Forces 13 101 13 [4,1,9,0,0,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step250784 : Forces 13 101 12 [4,1,9,0,0,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347632⟩, step347633⟩, True.intro⟩, True.intro⟩, step347634⟩, True.intro⟩, step347635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250785 : Forces 13 101 12 [4,1,9,0,0,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step250786 : Forces 13 101 12 [4,1,9,0,0,7,0,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step163722 : Forces 13 101 11 [4,1,9,0,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step250782⟩, step250783⟩, True.intro⟩, step250784⟩, step250785⟩, True.intro⟩, step250786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97762 : Forces 13 101 10 [4,1,9,0,0,7,0,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163722
  decide +kernel

theorem step163723 : Forces 13 101 11 [4,1,0,9,0,7,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163724 : Forces 13 101 11 [4,1,10,9,0,7,0,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c939878c520528c2944)] ?_
  decide +kernel

theorem step250787 : Forces 13 101 12 [4,1,0,9,10,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step250788 : Forces 13 101 12 [4,1,11,9,10,7,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step347636 : Forces 13 101 13 [4,1,0,9,10,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347637 : Forces 13 101 13 [4,1,12,9,10,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step347638 : Forces 13 101 13 [4,1,0,9,10,7,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step347639 : Forces 13 101 13 [4,1,0,9,10,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step250789 : Forces 13 101 12 [4,1,0,9,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347638⟩, True.intro⟩, step347639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250790 : Forces 13 101 12 [4,1,0,9,10,7,0,11,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step250791 : Forces 13 101 12 [4,1,0,9,10,7,0,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163725 : Forces 13 101 11 [4,1,0,9,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250789⟩, step250790⟩, True.intro⟩, step250791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250792 : Forces 13 101 12 [4,1,0,9,0,7,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step250793 : Forces 13 101 12 [4,1,11,9,0,7,10,0,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xc98a495250712830f18a40a51852882942),(1,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step347640 : Forces 13 101 13 [4,1,0,9,11,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347641 : Forces 13 101 13 [4,1,12,9,11,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step347642 : Forces 13 101 13 [4,1,0,9,11,7,10,12,3,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e34618828c2),(527,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step347643 : Forces 13 101 13 [4,1,0,9,11,7,10,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250794 : Forces 13 101 12 [4,1,0,9,11,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347642⟩, True.intro⟩, step347643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250795 : Forces 13 101 12 [4,1,0,9,0,7,10,11,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294726394834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step250796 : Forces 13 101 12 [4,1,0,9,0,7,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step163726 : Forces 13 101 11 [4,1,0,9,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250793⟩, True.intro⟩, step250794⟩, True.intro⟩, True.intro⟩, step250795⟩, True.intro⟩, step250796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163727 : Forces 13 101 11 [4,1,0,9,0,7,0,10,3,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x19314918a41524e622394834618828c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step163728 : Forces 13 101 11 [4,1,0,9,0,7,0,0,3,10,6,2] [] Required := by
  refine priced 5 [(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step97763 : Forces 13 101 10 [4,1,0,9,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163724⟩, True.intro⟩, step163725⟩, True.intro⟩, step163726⟩, step163727⟩, True.intro⟩, step163728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163729 : Forces 13 101 11 [4,1,0,0,9,7,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step347644 : Forces 13 101 13 [4,1,10,0,9,7,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step347645 : Forces 13 101 13 [4,1,10,12,9,7,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step403101 : Forces 13 101 14 [4,1,10,0,9,7,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403102 : Forces 13 101 14 [4,1,10,13,9,7,12,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step403103 : Forces 13 101 14 [4,1,10,0,9,7,12,13,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step403104 : Forces 13 101 14 [4,1,10,0,9,7,12,0,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step347646 : Forces 13 101 13 [4,1,10,0,9,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403103⟩, True.intro⟩, step403104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347647 : Forces 13 101 13 [4,1,10,0,9,7,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347648 : Forces 13 101 13 [4,1,10,0,9,7,0,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250797 : Forces 13 101 12 [4,1,10,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347645⟩, True.intro⟩, True.intro⟩, step347646⟩, step347647⟩, True.intro⟩, step347648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163730 : Forces 13 101 11 [4,1,10,0,9,7,0,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250797
  decide +kernel

theorem step250798 : Forces 13 101 12 [4,1,0,10,9,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step250799 : Forces 13 101 12 [4,1,11,10,9,7,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step347649 : Forces 13 101 13 [4,1,0,10,9,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347650 : Forces 13 101 13 [4,1,12,10,9,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step347651 : Forces 13 101 13 [4,1,0,10,9,7,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step347652 : Forces 13 101 13 [4,1,0,10,9,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step250800 : Forces 13 101 12 [4,1,0,10,9,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347651⟩, True.intro⟩, step347652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250801 : Forces 13 101 12 [4,1,0,10,9,7,0,11,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step250802 : Forces 13 101 12 [4,1,0,10,9,7,0,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163731 : Forces 13 101 11 [4,1,0,10,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250800⟩, step250801⟩, True.intro⟩, step250802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250803 : Forces 13 101 12 [4,1,0,0,9,7,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250804 : Forces 13 101 12 [4,1,11,0,9,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step347653 : Forces 13 101 13 [4,1,0,11,9,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347654 : Forces 13 101 13 [4,1,12,11,9,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step347655 : Forces 13 101 13 [4,1,0,11,9,7,10,12,3,0,6,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step347656 : Forces 13 101 13 [4,1,0,11,9,7,10,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250805 : Forces 13 101 12 [4,1,0,11,9,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347655⟩, True.intro⟩, step347656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347657 : Forces 13 101 13 [4,1,0,0,9,7,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step347658 : Forces 13 101 13 [4,1,12,0,9,7,10,11,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step347659 : Forces 13 101 13 [4,1,0,12,9,7,10,11,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step347660 : Forces 13 101 13 [4,1,0,0,9,7,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step250806 : Forces 13 101 12 [4,1,0,0,9,7,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step347657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347658⟩, step347659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250807 : Forces 13 101 12 [4,1,0,0,9,7,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step163732 : Forces 13 101 11 [4,1,0,0,9,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250804⟩, step250805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250806⟩, True.intro⟩, step250807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250808 : Forces 13 101 12 [4,1,0,0,9,7,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step250809 : Forces 13 101 12 [4,1,11,0,9,7,0,10,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250810 : Forces 13 101 12 [4,1,0,11,9,7,0,10,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step250811 : Forces 13 101 12 [4,1,0,0,9,7,11,10,3,0,6,2] [] Required := by
  refine priced 10000 [(333,p 0x326292314814a38f34618828c2),(667,p 0x326292314814a38d2c518828c2),(167,p 0xe18c4)] ?_
  decide +kernel

theorem step250812 : Forces 13 101 12 [4,1,0,0,9,7,0,10,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163733 : Forces 13 101 11 [4,1,0,0,9,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step250808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250809⟩, step250810⟩, True.intro⟩, True.intro⟩, step250811⟩, True.intro⟩, True.intro⟩, step250812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163734 : Forces 13 101 11 [4,1,0,0,9,7,0,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step97764 : Forces 13 101 10 [4,1,0,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163730⟩, step163731⟩, True.intro⟩, True.intro⟩, step163732⟩, step163733⟩, True.intro⟩, step163734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163735 : Forces 13 101 11 [4,1,0,0,0,7,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step347661 : Forces 13 101 13 [4,1,10,0,0,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step347662 : Forces 13 101 13 [4,1,10,12,0,7,9,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x64c524a92838941878c520528c2944)] ?_
  decide +kernel

theorem step403105 : Forces 13 101 14 [4,1,10,0,12,7,9,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403106 : Forces 13 101 14 [4,1,10,13,12,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step403107 : Forces 13 101 14 [4,1,10,0,12,7,9,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step403108 : Forces 13 101 14 [4,1,10,0,12,7,9,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step347663 : Forces 13 101 13 [4,1,10,0,12,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403107⟩, True.intro⟩, step403108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347664 : Forces 13 101 13 [4,1,10,0,0,7,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347665 : Forces 13 101 13 [4,1,10,0,0,7,9,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250813 : Forces 13 101 12 [4,1,10,0,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347662⟩, step347663⟩, True.intro⟩, True.intro⟩, step347664⟩, True.intro⟩, step347665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163736 : Forces 13 101 11 [4,1,10,0,0,7,9,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250813
  decide +kernel

theorem step250814 : Forces 13 101 12 [4,1,0,10,0,7,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step250815 : Forces 13 101 12 [4,1,11,10,0,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347666 : Forces 13 101 13 [4,1,0,10,11,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347667 : Forces 13 101 13 [4,1,12,10,11,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step347668 : Forces 13 101 13 [4,1,0,10,11,7,9,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step347669 : Forces 13 101 13 [4,1,0,10,11,7,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step250816 : Forces 13 101 12 [4,1,0,10,11,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347668⟩, True.intro⟩, step347669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250817 : Forces 13 101 12 [4,1,0,10,0,7,9,11,3,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0x64c5246290294726394834618828c2),(435,p 0x32629229481e314824418820c2),(434,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step250818 : Forces 13 101 12 [4,1,0,10,0,7,9,0,3,11,6,2] [] Required := by
  refine priced 10002 [(333,p 0x2e520e250622394824418820c2),(1334,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163737 : Forces 13 101 11 [4,1,0,10,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250815⟩, True.intro⟩, step250816⟩, True.intro⟩, True.intro⟩, step250817⟩, True.intro⟩, step250818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250819 : Forces 13 101 12 [4,1,0,0,10,7,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250820 : Forces 13 101 12 [4,1,11,0,10,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347670 : Forces 13 101 13 [4,1,0,11,10,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347671 : Forces 13 101 13 [4,1,12,11,10,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step347672 : Forces 13 101 13 [4,1,0,11,10,7,9,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step347673 : Forces 13 101 13 [4,1,0,11,10,7,9,0,3,12,6,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step250821 : Forces 13 101 12 [4,1,0,11,10,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347672⟩, True.intro⟩, step347673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347674 : Forces 13 101 13 [4,1,0,0,10,7,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step347675 : Forces 13 101 13 [4,1,12,0,10,7,9,11,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step347676 : Forces 13 101 13 [4,1,0,12,10,7,9,11,3,0,6,2] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34618828c2),(3,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step347677 : Forces 13 101 13 [4,1,0,0,10,7,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step250822 : Forces 13 101 12 [4,1,0,0,10,7,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step347674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347675⟩, step347676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250823 : Forces 13 101 12 [4,1,0,0,10,7,9,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step163738 : Forces 13 101 11 [4,1,0,0,10,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250820⟩, step250821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250822⟩, True.intro⟩, step250823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163739 : Forces 13 101 11 [4,1,0,0,0,7,9,10,3,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0xc98a48c520528e4cf2c518828c2),(588,p 0x64c52452903cd24418820c2),(393,p 0x2c91c318818c2),(196,p 0x162108)] ?_
  decide +kernel

theorem step163740 : Forces 13 101 11 [4,1,0,0,0,7,9,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step97765 : Forces 13 101 10 [4,1,0,0,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163736⟩, step163737⟩, step163738⟩, True.intro⟩, True.intro⟩, step163739⟩, True.intro⟩, step163740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97766 : Forces 13 101 10 [4,1,0,0,0,7,0,9,3,0,6,2] [] Required := by
  refine priced 10002 [(286,p 0x32629231482a49cc4cf34618828c2),(571,p 0x32629231482649cc44d2c518820c2),(286,p 0x32629229482649cc3cd24418820c2),(286,p 0x1ce71648e18c4)] ?_
  decide +kernel

theorem step97767 : Forces 13 101 10 [4,1,0,0,0,7,0,0,3,9,6,2] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47770 : Forces 13 101 9 [4,1,0,0,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step97761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97762⟩, step97763⟩, step97764⟩, True.intro⟩, step97765⟩, step97766⟩, True.intro⟩, step97767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20853 : Forces 13 101 8 [4,1,0,0,0,7,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47770
  decide +kernel

end Pure13L101

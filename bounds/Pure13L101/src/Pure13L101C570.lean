import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62943 : Forces 13 101 10 [1,3,0,0,8,0,0,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step116610 : Forces 13 101 11 [1,3,9,0,8,0,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step116611 : Forces 13 101 11 [1,3,9,10,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step186094 : Forces 13 101 12 [1,3,9,0,8,10,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step186095 : Forces 13 101 12 [1,3,9,11,8,10,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step409783 : Forces 13 101 15 [1,3,9,0,8,10,11,0,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409784 : Forces 13 101 15 [1,3,9,14,8,10,11,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step434687 : Forces 13 101 16 [1,3,9,0,8,10,11,14,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434688 : Forces 13 101 16 [1,3,9,15,8,10,11,14,6,0,2,5] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step434689 : Forces 13 101 16 [1,3,9,0,8,10,11,14,6,15,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step409785 : Forces 13 101 15 [1,3,9,0,8,10,11,14,6,0,2,5] [] Required := by
  refine splitGap ?_ step434687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409786 : Forces 13 101 15 [1,3,9,0,8,10,11,0,6,14,2,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step360821 : Forces 13 101 14 [1,3,9,0,8,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step409783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409785⟩, True.intro⟩, step409786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274540 : Forces 13 101 13 [1,3,9,0,8,10,11,0,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360821
  decide +kernel

theorem step186096 : Forces 13 101 12 [1,3,9,0,8,10,11,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step274540
  decide +kernel

theorem step186097 : Forces 13 101 12 [1,3,9,0,8,10,0,11,6,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step186098 : Forces 13 101 12 [1,3,9,0,8,10,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116612 : Forces 13 101 11 [1,3,9,0,8,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186095⟩, True.intro⟩, True.intro⟩, step186096⟩, step186097⟩, True.intro⟩, step186098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186099 : Forces 13 101 12 [1,3,9,0,8,0,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186100 : Forces 13 101 12 [1,3,9,11,8,0,10,0,6,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step409787 : Forces 13 101 15 [1,3,9,0,8,11,10,0,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409788 : Forces 13 101 15 [1,3,9,14,8,11,10,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step434690 : Forces 13 101 16 [1,3,9,0,8,11,10,14,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434691 : Forces 13 101 16 [1,3,9,15,8,11,10,14,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step434692 : Forces 13 101 16 [1,3,9,0,8,11,10,14,6,15,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step409789 : Forces 13 101 15 [1,3,9,0,8,11,10,14,6,0,2,5] [] Required := by
  refine splitGap ?_ step434690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409790 : Forces 13 101 15 [1,3,9,0,8,11,10,0,6,14,2,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step360822 : Forces 13 101 14 [1,3,9,0,8,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step409787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409789⟩, True.intro⟩, step409790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274541 : Forces 13 101 13 [1,3,9,0,8,11,10,0,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360822
  decide +kernel

theorem step186101 : Forces 13 101 12 [1,3,9,0,8,11,10,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step274541
  decide +kernel

theorem step186102 : Forces 13 101 12 [1,3,9,0,8,0,10,11,6,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x64c5245a9044731468a41852082902),(1,p 0x16a5063182108),(3,p 0x318c)] ?_
  decide +kernel

theorem step186103 : Forces 13 101 12 [1,3,9,0,8,0,10,0,6,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116613 : Forces 13 101 11 [1,3,9,0,8,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186100⟩, True.intro⟩, step186101⟩, True.intro⟩, step186102⟩, True.intro⟩, step186103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116614 : Forces 13 101 11 [1,3,9,0,8,0,0,10,6,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x19314916a41344731468a41852082902),(556,p 0x2d4a1e318c),(2777,p 0x1e318c)] ?_
  decide +kernel

theorem step116615 : Forces 13 101 11 [1,3,9,0,8,0,0,0,6,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62944 : Forces 13 101 10 [1,3,9,0,8,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116611⟩, True.intro⟩, step116612⟩, step116613⟩, step116614⟩, True.intro⟩, step116615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116616 : Forces 13 101 11 [1,3,0,9,8,0,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step116617 : Forces 13 101 11 [1,3,10,9,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step186104 : Forces 13 101 12 [1,3,0,9,8,10,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step186105 : Forces 13 101 12 [1,3,11,9,8,10,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step274542 : Forces 13 101 13 [1,3,0,9,8,10,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274543 : Forces 13 101 13 [1,3,12,9,8,10,11,0,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step274544 : Forces 13 101 13 [1,3,0,9,8,10,11,12,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step274545 : Forces 13 101 13 [1,3,0,9,8,10,11,0,6,12,2,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step186106 : Forces 13 101 12 [1,3,0,9,8,10,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274544⟩, True.intro⟩, step274545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186107 : Forces 13 101 12 [1,3,0,9,8,10,0,11,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step186108 : Forces 13 101 12 [1,3,0,9,8,10,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116618 : Forces 13 101 11 [1,3,0,9,8,10,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186106⟩, step186107⟩, True.intro⟩, step186108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186109 : Forces 13 101 12 [1,3,0,9,8,0,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186110 : Forces 13 101 12 [1,3,11,9,8,0,10,0,6,0,2,5] [] Required := by
  refine priced 10001 [(513,p 0x32629264a41c99262873103186),(256,p 0x1931492a4a0e4473143188),(257,p 0x193149264a0e4473143188),(256,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step274546 : Forces 13 101 13 [1,3,0,9,8,11,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274547 : Forces 13 101 13 [1,3,12,9,8,11,10,0,6,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step274548 : Forces 13 101 13 [1,3,0,9,8,11,10,12,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274549 : Forces 13 101 13 [1,3,0,9,8,11,10,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186111 : Forces 13 101 12 [1,3,0,9,8,11,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274548⟩, True.intro⟩, step274549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186112 : Forces 13 101 12 [1,3,0,9,8,0,10,11,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step186113 : Forces 13 101 12 [1,3,0,9,8,0,10,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step116619 : Forces 13 101 11 [1,3,0,9,8,0,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186110⟩, True.intro⟩, True.intro⟩, step186111⟩, True.intro⟩, step186112⟩, True.intro⟩, step186113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186114 : Forces 13 101 12 [1,3,0,9,8,0,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step186115 : Forces 13 101 12 [1,3,11,9,8,0,0,10,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x19314916a4134473143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step274550 : Forces 13 101 13 [1,3,0,9,8,11,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274551 : Forces 13 101 13 [1,3,12,9,8,11,0,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274552 : Forces 13 101 13 [1,3,0,9,8,11,12,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274553 : Forces 13 101 13 [1,3,0,9,8,11,0,10,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186116 : Forces 13 101 12 [1,3,0,9,8,11,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274552⟩, True.intro⟩, True.intro⟩, step274553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274554 : Forces 13 101 13 [1,3,0,9,8,0,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274555 : Forces 13 101 13 [1,3,12,9,8,0,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360823 : Forces 13 101 14 [1,3,0,9,8,12,11,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360824 : Forces 13 101 14 [1,3,13,9,8,12,11,10,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360825 : Forces 13 101 14 [1,3,0,9,8,12,11,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274556 : Forces 13 101 13 [1,3,0,9,8,12,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274557 : Forces 13 101 13 [1,3,0,9,8,0,11,10,6,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186117 : Forces 13 101 12 [1,3,0,9,8,0,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274555⟩, True.intro⟩, True.intro⟩, step274556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186118 : Forces 13 101 12 [1,3,0,9,8,0,0,10,6,11,2,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step116620 : Forces 13 101 11 [1,3,0,9,8,0,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186115⟩, True.intro⟩, True.intro⟩, step186116⟩, step186117⟩, True.intro⟩, True.intro⟩, step186118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116621 : Forces 13 101 11 [1,3,0,9,8,0,0,0,6,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62945 : Forces 13 101 10 [1,3,0,9,8,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116617⟩, True.intro⟩, True.intro⟩, step116618⟩, step116619⟩, step116620⟩, True.intro⟩, step116621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116622 : Forces 13 101 11 [1,3,0,0,8,9,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step186119 : Forces 13 101 12 [1,3,10,0,8,9,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step186120 : Forces 13 101 12 [1,3,10,11,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step274558 : Forces 13 101 13 [1,3,10,0,8,9,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274559 : Forces 13 101 13 [1,3,10,12,8,9,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step434693 : Forces 13 101 16 [1,3,10,0,8,9,11,12,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434694 : Forces 13 101 16 [1,3,10,15,8,9,11,12,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step434695 : Forces 13 101 16 [1,3,10,0,8,9,11,12,6,15,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409791 : Forces 13 101 15 [1,3,10,0,8,9,11,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step434693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360826 : Forces 13 101 14 [1,3,10,0,8,9,11,12,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409791
  decide +kernel

theorem step274560 : Forces 13 101 13 [1,3,10,0,8,9,11,12,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360826
  decide +kernel

theorem step274561 : Forces 13 101 13 [1,3,10,0,8,9,11,0,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186121 : Forces 13 101 12 [1,3,10,0,8,9,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274560⟩, True.intro⟩, step274561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186122 : Forces 13 101 12 [1,3,10,0,8,9,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step186123 : Forces 13 101 12 [1,3,10,0,8,9,0,0,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116623 : Forces 13 101 11 [1,3,10,0,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186120⟩, True.intro⟩, True.intro⟩, step186121⟩, step186122⟩, True.intro⟩, step186123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186124 : Forces 13 101 12 [1,3,0,10,8,9,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step186125 : Forces 13 101 12 [1,3,11,10,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step274562 : Forces 13 101 13 [1,3,0,10,8,9,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274563 : Forces 13 101 13 [1,3,12,10,8,9,11,0,6,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step274564 : Forces 13 101 13 [1,3,0,10,8,9,11,12,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step274565 : Forces 13 101 13 [1,3,0,10,8,9,11,0,6,12,2,5] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step186126 : Forces 13 101 12 [1,3,0,10,8,9,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274564⟩, True.intro⟩, step274565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186127 : Forces 13 101 12 [1,3,0,10,8,9,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step186128 : Forces 13 101 12 [1,3,0,10,8,9,0,0,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116624 : Forces 13 101 11 [1,3,0,10,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186126⟩, step186127⟩, True.intro⟩, step186128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186129 : Forces 13 101 12 [1,3,0,0,8,9,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step274566 : Forces 13 101 13 [1,3,11,0,8,9,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274567 : Forces 13 101 13 [1,3,11,12,8,9,10,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step360827 : Forces 13 101 14 [1,3,11,0,8,9,10,12,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360828 : Forces 13 101 14 [1,3,11,13,8,9,10,12,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step360829 : Forces 13 101 14 [1,3,11,0,8,9,10,12,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274568 : Forces 13 101 13 [1,3,11,0,8,9,10,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step360827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274569 : Forces 13 101 13 [1,3,11,0,8,9,10,0,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186130 : Forces 13 101 12 [1,3,11,0,8,9,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274568⟩, True.intro⟩, step274569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186131 : Forces 13 101 12 [1,3,0,11,8,9,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step186132 : Forces 13 101 12 [1,3,0,0,8,9,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step186133 : Forces 13 101 12 [1,3,0,0,8,9,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step116625 : Forces 13 101 11 [1,3,0,0,8,9,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186130⟩, step186131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186132⟩, True.intro⟩, step186133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186134 : Forces 13 101 12 [1,3,0,0,8,9,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step274570 : Forces 13 101 13 [1,3,11,0,8,9,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step274571 : Forces 13 101 13 [1,3,11,12,8,9,0,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step360830 : Forces 13 101 14 [1,3,11,0,8,9,12,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360831 : Forces 13 101 14 [1,3,11,13,8,9,12,10,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step360832 : Forces 13 101 14 [1,3,11,0,8,9,12,10,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274572 : Forces 13 101 13 [1,3,11,0,8,9,12,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274573 : Forces 13 101 13 [1,3,11,0,8,9,0,10,6,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186135 : Forces 13 101 12 [1,3,11,0,8,9,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274571⟩, True.intro⟩, True.intro⟩, step274572⟩, True.intro⟩, True.intro⟩, step274573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274574 : Forces 13 101 13 [1,3,0,11,8,9,0,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274575 : Forces 13 101 13 [1,3,12,11,8,9,0,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274576 : Forces 13 101 13 [1,3,0,11,8,9,12,10,6,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274577 : Forces 13 101 13 [1,3,0,11,8,9,0,10,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186136 : Forces 13 101 12 [1,3,0,11,8,9,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274576⟩, True.intro⟩, True.intro⟩, step274577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274578 : Forces 13 101 13 [1,3,0,0,8,9,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274579 : Forces 13 101 13 [1,3,12,0,8,9,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274580 : Forces 13 101 13 [1,3,0,12,8,9,11,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274581 : Forces 13 101 13 [1,3,0,0,8,9,11,10,6,12,2,5] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step186137 : Forces 13 101 12 [1,3,0,0,8,9,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274579⟩, step274580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186138 : Forces 13 101 12 [1,3,0,0,8,9,0,10,6,11,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step116626 : Forces 13 101 11 [1,3,0,0,8,9,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186135⟩, step186136⟩, True.intro⟩, True.intro⟩, step186137⟩, True.intro⟩, True.intro⟩, step186138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116627 : Forces 13 101 11 [1,3,0,0,8,9,0,0,6,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62946 : Forces 13 101 10 [1,3,0,0,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116623⟩, step116624⟩, True.intro⟩, True.intro⟩, step116625⟩, step116626⟩, True.intro⟩, step116627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116628 : Forces 13 101 11 [1,3,0,0,8,0,9,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step186139 : Forces 13 101 12 [1,3,10,0,8,0,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186140 : Forces 13 101 12 [1,3,10,11,8,0,9,0,6,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step274582 : Forces 13 101 13 [1,3,10,0,8,11,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274583 : Forces 13 101 13 [1,3,10,12,8,11,9,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step434696 : Forces 13 101 16 [1,3,10,0,8,11,9,12,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434697 : Forces 13 101 16 [1,3,10,15,8,11,9,12,6,0,2,5] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step434698 : Forces 13 101 16 [1,3,10,0,8,11,9,12,6,15,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step409792 : Forces 13 101 15 [1,3,10,0,8,11,9,12,6,0,2,5] [] Required := by
  refine splitGap ?_ step434696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360833 : Forces 13 101 14 [1,3,10,0,8,11,9,12,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409792
  decide +kernel

theorem step274584 : Forces 13 101 13 [1,3,10,0,8,11,9,12,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360833
  decide +kernel

theorem step274585 : Forces 13 101 13 [1,3,10,0,8,11,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186141 : Forces 13 101 12 [1,3,10,0,8,11,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274584⟩, True.intro⟩, step274585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274586 : Forces 13 101 13 [1,3,10,0,8,0,9,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step274587 : Forces 13 101 13 [1,3,10,12,8,0,9,11,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step274588 : Forces 13 101 13 [1,3,10,0,8,12,9,11,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274589 : Forces 13 101 13 [1,3,10,0,8,0,9,11,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186142 : Forces 13 101 12 [1,3,10,0,8,0,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274587⟩, True.intro⟩, step274588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186143 : Forces 13 101 12 [1,3,10,0,8,0,9,0,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116629 : Forces 13 101 11 [1,3,10,0,8,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186140⟩, True.intro⟩, step186141⟩, True.intro⟩, step186142⟩, True.intro⟩, step186143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186144 : Forces 13 101 12 [1,3,0,10,8,0,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186145 : Forces 13 101 12 [1,3,11,10,8,0,9,0,6,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step274590 : Forces 13 101 13 [1,3,0,10,8,11,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step274591 : Forces 13 101 13 [1,3,12,10,8,11,9,0,6,0,2,5] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step274592 : Forces 13 101 13 [1,3,0,10,8,11,9,12,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step274593 : Forces 13 101 13 [1,3,0,10,8,11,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186146 : Forces 13 101 12 [1,3,0,10,8,11,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274592⟩, True.intro⟩, step274593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274594 : Forces 13 101 13 [1,3,0,10,8,0,9,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274595 : Forces 13 101 13 [1,3,12,10,8,0,9,11,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step274596 : Forces 13 101 13 [1,3,0,10,8,12,9,11,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274597 : Forces 13 101 13 [1,3,0,10,8,0,9,11,6,12,2,5] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step186147 : Forces 13 101 12 [1,3,0,10,8,0,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274595⟩, True.intro⟩, True.intro⟩, step274596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186148 : Forces 13 101 12 [1,3,0,10,8,0,9,0,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116630 : Forces 13 101 11 [1,3,0,10,8,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186145⟩, True.intro⟩, True.intro⟩, step186146⟩, True.intro⟩, step186147⟩, True.intro⟩, step186148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186149 : Forces 13 101 12 [1,3,0,0,8,10,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step274598 : Forces 13 101 13 [1,3,11,0,8,10,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274599 : Forces 13 101 13 [1,3,11,12,8,10,9,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274600 : Forces 13 101 13 [1,3,11,0,8,10,9,12,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step274601 : Forces 13 101 13 [1,3,11,0,8,10,9,0,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186150 : Forces 13 101 12 [1,3,11,0,8,10,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step274598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274600⟩, True.intro⟩, step274601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186151 : Forces 13 101 12 [1,3,0,11,8,10,9,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274602 : Forces 13 101 13 [1,3,0,0,8,10,9,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step360834 : Forces 13 101 14 [1,3,12,0,8,10,9,11,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360835 : Forces 13 101 14 [1,3,12,13,8,10,9,11,6,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step360836 : Forces 13 101 14 [1,3,12,0,8,10,9,11,6,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step274603 : Forces 13 101 13 [1,3,12,0,8,10,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step360834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274604 : Forces 13 101 13 [1,3,0,12,8,10,9,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step274605 : Forces 13 101 13 [1,3,0,0,8,10,9,11,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step186152 : Forces 13 101 12 [1,3,0,0,8,10,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step274602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274603⟩, step274604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186153 : Forces 13 101 12 [1,3,0,0,8,10,9,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116631 : Forces 13 101 11 [1,3,0,0,8,10,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step186149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186150⟩, step186151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186152⟩, True.intro⟩, step186153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186154 : Forces 13 101 12 [1,3,0,0,8,0,9,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step274606 : Forces 13 101 13 [1,3,11,0,8,0,9,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step360837 : Forces 13 101 14 [1,3,11,12,8,0,9,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449469 : Forces 13 101 18 [1,3,11,12,8,13,9,10,6,0,2,5] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449470 : Forces 13 101 18 [1,3,11,12,8,13,9,10,6,17,2,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step445362 : Forces 13 101 17 [1,3,11,12,8,13,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step449469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434699 : Forces 13 101 16 [1,3,11,12,8,13,9,10,6,0,2,5] [] Required := by
  refine advance 7 9 ?_ step445362
  decide +kernel

theorem step409793 : Forces 13 101 15 [1,3,11,12,8,13,9,10,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step434699
  decide +kernel

theorem step360838 : Forces 13 101 14 [1,3,11,12,8,13,9,10,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step409793
  decide +kernel

theorem step360839 : Forces 13 101 14 [1,3,11,12,8,0,9,10,6,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274607 : Forces 13 101 13 [1,3,11,12,8,0,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360840 : Forces 13 101 14 [1,3,11,0,8,12,9,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360841 : Forces 13 101 14 [1,3,11,13,8,12,9,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step360842 : Forces 13 101 14 [1,3,11,0,8,12,9,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274608 : Forces 13 101 13 [1,3,11,0,8,12,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step360840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274609 : Forces 13 101 13 [1,3,11,0,8,0,9,10,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step186155 : Forces 13 101 12 [1,3,11,0,8,0,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step274606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274607⟩, True.intro⟩, step274608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186156 : Forces 13 101 12 [1,3,0,11,8,0,9,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step186157 : Forces 13 101 12 [1,3,0,0,8,11,9,10,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186158 : Forces 13 101 12 [1,3,0,0,8,0,9,10,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step116632 : Forces 13 101 11 [1,3,0,0,8,0,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step186154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186155⟩, step186156⟩, True.intro⟩, step186157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116633 : Forces 13 101 11 [1,3,0,0,8,0,9,0,6,10,2,5] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step62947 : Forces 13 101 10 [1,3,0,0,8,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step116628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116629⟩, step116630⟩, True.intro⟩, step116631⟩, True.intro⟩, step116632⟩, True.intro⟩, step116633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116634 : Forces 13 101 11 [1,3,0,0,8,0,0,9,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step186159 : Forces 13 101 12 [1,3,10,0,8,0,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step186160 : Forces 13 101 12 [1,3,10,11,8,0,0,9,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x19314916a4134473143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step274610 : Forces 13 101 13 [1,3,10,0,8,11,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step274611 : Forces 13 101 13 [1,3,10,12,8,11,0,9,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step445363 : Forces 13 101 17 [1,3,10,0,8,11,12,9,6,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445364 : Forces 13 101 17 [1,3,10,16,8,11,12,9,6,0,2,5] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step445365 : Forces 13 101 17 [1,3,10,0,8,11,12,9,6,16,2,5] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step434700 : Forces 13 101 16 [1,3,10,0,8,11,12,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step445363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409794 : Forces 13 101 15 [1,3,10,0,8,11,12,9,6,0,2,5] [] Required := by
  refine advance 7 9 ?_ step434700
  decide +kernel

theorem step360843 : Forces 13 101 14 [1,3,10,0,8,11,12,9,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409794
  decide +kernel

theorem step274612 : Forces 13 101 13 [1,3,10,0,8,11,12,9,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360843
  decide +kernel

theorem step274613 : Forces 13 101 13 [1,3,10,0,8,11,0,9,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186161 : Forces 13 101 12 [1,3,10,0,8,11,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274611⟩, True.intro⟩, True.intro⟩, step274612⟩, True.intro⟩, True.intro⟩, step274613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274614 : Forces 13 101 13 [1,3,10,0,8,0,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step274615 : Forces 13 101 13 [1,3,10,12,8,0,11,9,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step274616 : Forces 13 101 13 [1,3,10,0,8,12,11,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274617 : Forces 13 101 13 [1,3,10,0,8,0,11,9,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186162 : Forces 13 101 12 [1,3,10,0,8,0,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274615⟩, True.intro⟩, step274616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186163 : Forces 13 101 12 [1,3,10,0,8,0,0,9,6,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116635 : Forces 13 101 11 [1,3,10,0,8,0,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186160⟩, True.intro⟩, step186161⟩, step186162⟩, True.intro⟩, True.intro⟩, step186163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186164 : Forces 13 101 12 [1,3,0,10,8,0,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step186165 : Forces 13 101 12 [1,3,11,10,8,0,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274618 : Forces 13 101 13 [1,3,0,10,8,11,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274619 : Forces 13 101 13 [1,3,12,10,8,11,0,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360844 : Forces 13 101 14 [1,3,0,10,8,11,12,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360845 : Forces 13 101 14 [1,3,13,10,8,11,12,9,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360846 : Forces 13 101 14 [1,3,0,10,8,11,12,9,6,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274620 : Forces 13 101 13 [1,3,0,10,8,11,12,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274621 : Forces 13 101 13 [1,3,0,10,8,11,0,9,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step186166 : Forces 13 101 12 [1,3,0,10,8,11,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274620⟩, True.intro⟩, True.intro⟩, step274621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274622 : Forces 13 101 13 [1,3,0,10,8,0,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274623 : Forces 13 101 13 [1,3,12,10,8,0,11,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274624 : Forces 13 101 13 [1,3,0,10,8,12,11,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step274625 : Forces 13 101 13 [1,3,0,10,8,0,11,9,6,12,2,5] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step186167 : Forces 13 101 12 [1,3,0,10,8,0,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274623⟩, True.intro⟩, True.intro⟩, step274624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186168 : Forces 13 101 12 [1,3,0,10,8,0,0,9,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116636 : Forces 13 101 11 [1,3,0,10,8,0,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186165⟩, True.intro⟩, True.intro⟩, step186166⟩, step186167⟩, True.intro⟩, True.intro⟩, step186168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186169 : Forces 13 101 12 [1,3,0,0,8,10,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step186170 : Forces 13 101 12 [1,3,11,0,8,10,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274626 : Forces 13 101 13 [1,3,0,11,8,10,0,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274627 : Forces 13 101 13 [1,3,12,11,8,10,0,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360847 : Forces 13 101 14 [1,3,0,11,8,10,12,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360848 : Forces 13 101 14 [1,3,13,11,8,10,12,9,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step360849 : Forces 13 101 14 [1,3,0,11,8,10,12,9,6,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274628 : Forces 13 101 13 [1,3,0,11,8,10,12,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step360847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274629 : Forces 13 101 13 [1,3,0,11,8,10,0,9,6,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step186171 : Forces 13 101 12 [1,3,0,11,8,10,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274628⟩, True.intro⟩, True.intro⟩, step274629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274630 : Forces 13 101 13 [1,3,0,0,8,10,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274631 : Forces 13 101 13 [1,3,12,0,8,10,11,9,6,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274632 : Forces 13 101 13 [1,3,0,12,8,10,11,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step274633 : Forces 13 101 13 [1,3,0,0,8,10,11,9,6,12,2,5] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step186172 : Forces 13 101 12 [1,3,0,0,8,10,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step274630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274631⟩, step274632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186173 : Forces 13 101 12 [1,3,0,0,8,10,0,9,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116637 : Forces 13 101 11 [1,3,0,0,8,10,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186170⟩, step186171⟩, True.intro⟩, True.intro⟩, step186172⟩, True.intro⟩, True.intro⟩, step186173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186174 : Forces 13 101 12 [1,3,0,0,8,0,10,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step186175 : Forces 13 101 12 [1,3,11,0,8,0,10,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step186176 : Forces 13 101 12 [1,3,0,11,8,0,10,9,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step186177 : Forces 13 101 12 [1,3,0,0,8,11,10,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step186178 : Forces 13 101 12 [1,3,0,0,8,0,10,9,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step116638 : Forces 13 101 11 [1,3,0,0,8,0,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step186174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186175⟩, step186176⟩, True.intro⟩, step186177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116639 : Forces 13 101 11 [1,3,0,0,8,0,0,9,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62948 : Forces 13 101 10 [1,3,0,0,8,0,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step116634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116635⟩, step116636⟩, True.intro⟩, step116637⟩, step116638⟩, True.intro⟩, True.intro⟩, step116639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62949 : Forces 13 101 10 [1,3,0,0,8,0,0,0,6,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step29535 : Forces 13 101 9 [1,3,0,0,8,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step62943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62944⟩, step62945⟩, True.intro⟩, step62946⟩, step62947⟩, step62948⟩, True.intro⟩, step62949⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

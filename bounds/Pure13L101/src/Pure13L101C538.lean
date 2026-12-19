import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62719 : Forces 13 101 10 [1,3,0,0,0,7,0,0,5,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115804 : Forces 13 101 11 [1,3,9,0,0,7,0,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step115805 : Forces 13 101 11 [1,3,9,10,0,7,0,0,5,0,2,6] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step184008 : Forces 13 101 12 [1,3,9,0,10,7,0,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step184009 : Forces 13 101 12 [1,3,9,11,10,7,0,0,5,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step409346 : Forces 13 101 15 [1,3,9,0,10,7,11,0,5,0,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409347 : Forces 13 101 15 [1,3,9,14,10,7,11,0,5,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step434498 : Forces 13 101 16 [1,3,9,0,10,7,11,14,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434499 : Forces 13 101 16 [1,3,9,15,10,7,11,14,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step434500 : Forces 13 101 16 [1,3,9,0,10,7,11,14,5,15,2,6] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step409348 : Forces 13 101 15 [1,3,9,0,10,7,11,14,5,0,2,6] [] Required := by
  refine splitGap ?_ step434498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409349 : Forces 13 101 15 [1,3,9,0,10,7,11,0,5,14,2,6] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step359537 : Forces 13 101 14 [1,3,9,0,10,7,11,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step409346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409348⟩, True.intro⟩, step409349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271673 : Forces 13 101 13 [1,3,9,0,10,7,11,0,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step359537
  decide +kernel

theorem step184010 : Forces 13 101 12 [1,3,9,0,10,7,11,0,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step271673
  decide +kernel

theorem step184011 : Forces 13 101 12 [1,3,9,0,10,7,0,11,5,0,2,6] [] Required := by
  refine priced 10 [(1,p 0xc98a48b520992730739468a41852082902),(1,p 0x16a50739c2108),(2,p 0x39ce)] ?_
  decide +kernel

theorem step184012 : Forces 13 101 12 [1,3,9,0,10,7,0,0,5,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115806 : Forces 13 101 11 [1,3,9,0,10,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184009⟩, True.intro⟩, True.intro⟩, step184010⟩, step184011⟩, True.intro⟩, step184012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184013 : Forces 13 101 12 [1,3,9,0,0,7,10,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step184014 : Forces 13 101 12 [1,3,9,11,0,7,10,0,5,0,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step409350 : Forces 13 101 15 [1,3,9,0,11,7,10,0,5,0,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409351 : Forces 13 101 15 [1,3,9,14,11,7,10,0,5,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step434501 : Forces 13 101 16 [1,3,9,0,11,7,10,14,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434502 : Forces 13 101 16 [1,3,9,15,11,7,10,14,5,0,2,6] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step434503 : Forces 13 101 16 [1,3,9,0,11,7,10,14,5,15,2,6] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step409352 : Forces 13 101 15 [1,3,9,0,11,7,10,14,5,0,2,6] [] Required := by
  refine splitGap ?_ step434501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409353 : Forces 13 101 15 [1,3,9,0,11,7,10,0,5,14,2,6] [] Required := by
  refine priced 5 [(1,p 0x54941c58841842082102)] ?_
  decide +kernel

theorem step359538 : Forces 13 101 14 [1,3,9,0,11,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step409350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409352⟩, True.intro⟩, step409353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271674 : Forces 13 101 13 [1,3,9,0,11,7,10,0,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step359538
  decide +kernel

theorem step184015 : Forces 13 101 12 [1,3,9,0,11,7,10,0,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step271674
  decide +kernel

theorem step184016 : Forces 13 101 12 [1,3,9,0,0,7,10,11,5,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x3262922d481e68841842082102),(1,p 0x2d4a1a2108),(3,p 0x162108)] ?_
  decide +kernel

theorem step184017 : Forces 13 101 12 [1,3,9,0,0,7,10,0,5,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115807 : Forces 13 101 11 [1,3,9,0,0,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184014⟩, step184015⟩, True.intro⟩, True.intro⟩, step184016⟩, True.intro⟩, step184017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115808 : Forces 13 101 11 [1,3,9,0,0,7,0,10,5,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68a41842082102),(2,p 0x1ce7162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step115809 : Forces 13 101 11 [1,3,9,0,0,7,0,0,5,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62720 : Forces 13 101 10 [1,3,9,0,0,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115805⟩, step115806⟩, True.intro⟩, step115807⟩, step115808⟩, True.intro⟩, step115809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115810 : Forces 13 101 11 [1,3,0,9,0,7,0,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115811 : Forces 13 101 11 [1,3,10,9,0,7,0,0,5,0,2,6] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step184018 : Forces 13 101 12 [1,3,0,9,10,7,0,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184019 : Forces 13 101 12 [1,3,11,9,10,7,0,0,5,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step271675 : Forces 13 101 13 [1,3,0,9,10,7,11,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271676 : Forces 13 101 13 [1,3,12,9,10,7,11,0,5,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step271677 : Forces 13 101 13 [1,3,0,9,10,7,11,12,5,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271678 : Forces 13 101 13 [1,3,0,9,10,7,11,0,5,12,2,6] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step184020 : Forces 13 101 12 [1,3,0,9,10,7,11,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271677⟩, True.intro⟩, step271678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184021 : Forces 13 101 12 [1,3,0,9,10,7,0,11,5,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step184022 : Forces 13 101 12 [1,3,0,9,10,7,0,0,5,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115812 : Forces 13 101 11 [1,3,0,9,10,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184020⟩, step184021⟩, True.intro⟩, step184022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184023 : Forces 13 101 12 [1,3,0,9,0,7,10,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184024 : Forces 13 101 12 [1,3,11,9,0,7,10,0,5,0,2,6] [] Required := by
  refine priced 10003 [(556,p 0xc98a493250712830f18a40a51852882942),(1111,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step271679 : Forces 13 101 13 [1,3,0,9,11,7,10,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271680 : Forces 13 101 13 [1,3,12,9,11,7,10,0,5,0,2,6] [] Required := by
  refine priced 10000 [(263,p 0x64c524c9483894184a0a),(526,p 0x64c524b9283894184a0a),(527,p 0x19314926420e)] ?_
  decide +kernel

theorem step271681 : Forces 13 101 13 [1,3,0,9,11,7,10,12,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271682 : Forces 13 101 13 [1,3,0,9,11,7,10,0,5,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step184025 : Forces 13 101 12 [1,3,0,9,11,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271681⟩, True.intro⟩, step271682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271683 : Forces 13 101 13 [1,3,0,9,0,7,10,11,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271684 : Forces 13 101 13 [1,3,12,9,0,7,10,11,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271685 : Forces 13 101 13 [1,3,0,9,12,7,10,11,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271686 : Forces 13 101 13 [1,3,0,9,0,7,10,11,5,12,2,6] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step184026 : Forces 13 101 12 [1,3,0,9,0,7,10,11,5,0,2,6] [] Required := by
  refine splitGap ?_ step271683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271684⟩, True.intro⟩, step271685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184027 : Forces 13 101 12 [1,3,0,9,0,7,10,0,5,11,2,6] [] Required := by
  refine priced 10002 [(833,p 0x2e4a0e21061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step115813 : Forces 13 101 11 [1,3,0,9,0,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184024⟩, True.intro⟩, step184025⟩, True.intro⟩, True.intro⟩, step184026⟩, True.intro⟩, step184027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184028 : Forces 13 101 12 [1,3,0,9,0,7,0,10,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184029 : Forces 13 101 12 [1,3,11,9,0,7,0,10,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step184030 : Forces 13 101 12 [1,3,0,9,11,7,0,10,5,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step271687 : Forces 13 101 13 [1,3,0,9,0,7,11,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271688 : Forces 13 101 13 [1,3,12,9,0,7,11,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271689 : Forces 13 101 13 [1,3,0,9,12,7,11,10,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271690 : Forces 13 101 13 [1,3,0,9,0,7,11,10,5,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step184031 : Forces 13 101 12 [1,3,0,9,0,7,11,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271688⟩, True.intro⟩, step271689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184032 : Forces 13 101 12 [1,3,0,9,0,7,0,10,5,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115814 : Forces 13 101 11 [1,3,0,9,0,7,0,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step184028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184029⟩, True.intro⟩, step184030⟩, True.intro⟩, step184031⟩, True.intro⟩, True.intro⟩, step184032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115815 : Forces 13 101 11 [1,3,0,9,0,7,0,0,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62721 : Forces 13 101 10 [1,3,0,9,0,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115811⟩, True.intro⟩, step115812⟩, True.intro⟩, step115813⟩, step115814⟩, True.intro⟩, step115815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115816 : Forces 13 101 11 [1,3,0,0,9,7,0,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step184033 : Forces 13 101 12 [1,3,10,0,9,7,0,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step184034 : Forces 13 101 12 [1,3,10,11,9,7,0,0,5,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step271691 : Forces 13 101 13 [1,3,10,0,9,7,11,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271692 : Forces 13 101 13 [1,3,10,12,9,7,11,0,5,0,2,6] [] Required := by
  refine priced 10000 [(263,p 0x64c524c9483894184a0a),(526,p 0x64c524b9283894184a0a),(527,p 0x19314926420e)] ?_
  decide +kernel

theorem step434504 : Forces 13 101 16 [1,3,10,0,9,7,11,12,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434505 : Forces 13 101 16 [1,3,10,15,9,7,11,12,5,0,2,6] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step434506 : Forces 13 101 16 [1,3,10,0,9,7,11,12,5,15,2,6] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step409354 : Forces 13 101 15 [1,3,10,0,9,7,11,12,5,0,2,6] [] Required := by
  refine splitGap ?_ step434504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359539 : Forces 13 101 14 [1,3,10,0,9,7,11,12,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409354
  decide +kernel

theorem step271693 : Forces 13 101 13 [1,3,10,0,9,7,11,12,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359539
  decide +kernel

theorem step271694 : Forces 13 101 13 [1,3,10,0,9,7,11,0,5,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184035 : Forces 13 101 12 [1,3,10,0,9,7,11,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271693⟩, True.intro⟩, step271694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184036 : Forces 13 101 12 [1,3,10,0,9,7,0,11,5,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step184037 : Forces 13 101 12 [1,3,10,0,9,7,0,0,5,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115817 : Forces 13 101 11 [1,3,10,0,9,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184034⟩, True.intro⟩, True.intro⟩, step184035⟩, step184036⟩, True.intro⟩, step184037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184038 : Forces 13 101 12 [1,3,0,10,9,7,0,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184039 : Forces 13 101 12 [1,3,11,10,9,7,0,0,5,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step271695 : Forces 13 101 13 [1,3,0,10,9,7,11,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271696 : Forces 13 101 13 [1,3,12,10,9,7,11,0,5,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step359540 : Forces 13 101 14 [1,3,0,10,9,7,11,12,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359541 : Forces 13 101 14 [1,3,13,10,9,7,11,12,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step359542 : Forces 13 101 14 [1,3,0,10,9,7,11,12,5,13,2,6] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step271697 : Forces 13 101 13 [1,3,0,10,9,7,11,12,5,0,2,6] [] Required := by
  refine splitGap ?_ step359540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271698 : Forces 13 101 13 [1,3,0,10,9,7,11,0,5,12,2,6] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step184040 : Forces 13 101 12 [1,3,0,10,9,7,11,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271697⟩, True.intro⟩, step271698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184041 : Forces 13 101 12 [1,3,0,10,9,7,0,11,5,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step184042 : Forces 13 101 12 [1,3,0,10,9,7,0,0,5,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115818 : Forces 13 101 11 [1,3,0,10,9,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184040⟩, step184041⟩, True.intro⟩, step184042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184043 : Forces 13 101 12 [1,3,0,0,9,7,10,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step271699 : Forces 13 101 13 [1,3,11,0,9,7,10,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271700 : Forces 13 101 13 [1,3,11,12,9,7,10,0,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271701 : Forces 13 101 13 [1,3,11,0,9,7,10,12,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271702 : Forces 13 101 13 [1,3,11,0,9,7,10,0,5,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184044 : Forces 13 101 12 [1,3,11,0,9,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271701⟩, True.intro⟩, step271702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271703 : Forces 13 101 13 [1,3,0,11,9,7,10,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271704 : Forces 13 101 13 [1,3,12,11,9,7,10,0,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271705 : Forces 13 101 13 [1,3,0,11,9,7,10,12,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271706 : Forces 13 101 13 [1,3,0,11,9,7,10,0,5,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step184045 : Forces 13 101 12 [1,3,0,11,9,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271705⟩, True.intro⟩, step271706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184046 : Forces 13 101 12 [1,3,0,0,9,7,10,11,5,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step184047 : Forces 13 101 12 [1,3,0,0,9,7,10,0,5,11,2,6] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step115819 : Forces 13 101 11 [1,3,0,0,9,7,10,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184044⟩, step184045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184046⟩, True.intro⟩, step184047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184048 : Forces 13 101 12 [1,3,0,0,9,7,0,10,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184049 : Forces 13 101 12 [1,3,11,0,9,7,0,10,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step184050 : Forces 13 101 12 [1,3,0,11,9,7,0,10,5,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step271707 : Forces 13 101 13 [1,3,0,0,9,7,11,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271708 : Forces 13 101 13 [1,3,12,0,9,7,11,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271709 : Forces 13 101 13 [1,3,0,12,9,7,11,10,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271710 : Forces 13 101 13 [1,3,0,0,9,7,11,10,5,12,2,6] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step184051 : Forces 13 101 12 [1,3,0,0,9,7,11,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271708⟩, step271709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184052 : Forces 13 101 12 [1,3,0,0,9,7,0,10,5,11,2,6] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step115820 : Forces 13 101 11 [1,3,0,0,9,7,0,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step184048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184049⟩, step184050⟩, True.intro⟩, True.intro⟩, step184051⟩, True.intro⟩, True.intro⟩, step184052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115821 : Forces 13 101 11 [1,3,0,0,9,7,0,0,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step62722 : Forces 13 101 10 [1,3,0,0,9,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115817⟩, step115818⟩, True.intro⟩, True.intro⟩, step115819⟩, step115820⟩, True.intro⟩, step115821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115822 : Forces 13 101 11 [1,3,0,0,0,7,9,0,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step184053 : Forces 13 101 12 [1,3,10,0,0,7,9,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step184054 : Forces 13 101 12 [1,3,10,11,0,7,9,0,5,0,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step271711 : Forces 13 101 13 [1,3,10,0,11,7,9,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271712 : Forces 13 101 13 [1,3,10,12,11,7,9,0,5,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step434507 : Forces 13 101 16 [1,3,10,0,11,7,9,12,5,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434508 : Forces 13 101 16 [1,3,10,15,11,7,9,12,5,0,2,6] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step434509 : Forces 13 101 16 [1,3,10,0,11,7,9,12,5,15,2,6] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409355 : Forces 13 101 15 [1,3,10,0,11,7,9,12,5,0,2,6] [] Required := by
  refine splitGap ?_ step434507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359543 : Forces 13 101 14 [1,3,10,0,11,7,9,12,5,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409355
  decide +kernel

theorem step271713 : Forces 13 101 13 [1,3,10,0,11,7,9,12,5,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359543
  decide +kernel

theorem step271714 : Forces 13 101 13 [1,3,10,0,11,7,9,0,5,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step184055 : Forces 13 101 12 [1,3,10,0,11,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271713⟩, True.intro⟩, step271714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184056 : Forces 13 101 12 [1,3,10,0,0,7,9,11,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step184057 : Forces 13 101 12 [1,3,10,0,0,7,9,0,5,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115823 : Forces 13 101 11 [1,3,10,0,0,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184054⟩, step184055⟩, True.intro⟩, True.intro⟩, step184056⟩, True.intro⟩, step184057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184058 : Forces 13 101 12 [1,3,0,10,0,7,9,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step184059 : Forces 13 101 12 [1,3,11,10,0,7,9,0,5,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step271715 : Forces 13 101 13 [1,3,0,10,11,7,9,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271716 : Forces 13 101 13 [1,3,12,10,11,7,9,0,5,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271717 : Forces 13 101 13 [1,3,0,10,11,7,9,12,5,0,2,6] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step271718 : Forces 13 101 13 [1,3,0,10,11,7,9,0,5,12,2,6] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c24418820c2),(1,p 0x4c941c420c24318818c2)] ?_
  decide +kernel

theorem step184060 : Forces 13 101 12 [1,3,0,10,11,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271717⟩, True.intro⟩, step271718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184061 : Forces 13 101 12 [1,3,0,10,0,7,9,11,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step184062 : Forces 13 101 12 [1,3,0,10,0,7,9,0,5,11,2,6] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step115824 : Forces 13 101 11 [1,3,0,10,0,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184059⟩, True.intro⟩, step184060⟩, True.intro⟩, True.intro⟩, step184061⟩, True.intro⟩, step184062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184063 : Forces 13 101 12 [1,3,0,0,10,7,9,0,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step271719 : Forces 13 101 13 [1,3,11,0,10,7,9,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271720 : Forces 13 101 13 [1,3,11,12,10,7,9,0,5,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271721 : Forces 13 101 13 [1,3,11,0,10,7,9,12,5,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271722 : Forces 13 101 13 [1,3,11,0,10,7,9,0,5,12,2,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184064 : Forces 13 101 12 [1,3,11,0,10,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271721⟩, True.intro⟩, step271722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271723 : Forces 13 101 13 [1,3,0,11,10,7,9,0,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271724 : Forces 13 101 13 [1,3,12,11,10,7,9,0,5,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271725 : Forces 13 101 13 [1,3,0,11,10,7,9,12,5,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271726 : Forces 13 101 13 [1,3,0,11,10,7,9,0,5,12,2,6] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step184065 : Forces 13 101 12 [1,3,0,11,10,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step271723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271725⟩, True.intro⟩, step271726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184066 : Forces 13 101 12 [1,3,0,0,10,7,9,11,5,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step184067 : Forces 13 101 12 [1,3,0,0,10,7,9,0,5,11,2,6] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step115825 : Forces 13 101 11 [1,3,0,0,10,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step184063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184064⟩, step184065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184066⟩, True.intro⟩, step184067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184068 : Forces 13 101 12 [1,3,0,0,0,7,9,10,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step184069 : Forces 13 101 12 [1,3,11,0,0,7,9,10,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step271727 : Forces 13 101 13 [1,3,0,11,0,7,9,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271728 : Forces 13 101 13 [1,3,12,11,0,7,9,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271729 : Forces 13 101 13 [1,3,0,11,12,7,9,10,5,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271730 : Forces 13 101 13 [1,3,0,11,0,7,9,10,5,12,2,6] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step184070 : Forces 13 101 12 [1,3,0,11,0,7,9,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271728⟩, True.intro⟩, step271729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271731 : Forces 13 101 13 [1,3,0,0,11,7,9,10,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271732 : Forces 13 101 13 [1,3,12,0,11,7,9,10,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step359544 : Forces 13 101 14 [1,3,0,12,11,7,9,10,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359545 : Forces 13 101 14 [1,3,13,12,11,7,9,10,5,0,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step359546 : Forces 13 101 14 [1,3,0,12,11,7,9,10,5,13,2,6] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step271733 : Forces 13 101 13 [1,3,0,12,11,7,9,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step359544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271734 : Forces 13 101 13 [1,3,0,0,11,7,9,10,5,12,2,6] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step184071 : Forces 13 101 12 [1,3,0,0,11,7,9,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step271731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271732⟩, step271733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184072 : Forces 13 101 12 [1,3,0,0,0,7,9,10,5,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115826 : Forces 13 101 11 [1,3,0,0,0,7,9,10,5,0,2,6] [] Required := by
  refine splitGap ?_ step184068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184069⟩, step184070⟩, step184071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115827 : Forces 13 101 11 [1,3,0,0,0,7,9,0,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step62723 : Forces 13 101 10 [1,3,0,0,0,7,9,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step115822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115823⟩, step115824⟩, step115825⟩, True.intro⟩, True.intro⟩, step115826⟩, True.intro⟩, step115827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115828 : Forces 13 101 11 [1,3,0,0,0,7,0,9,5,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115829 : Forces 13 101 11 [1,3,10,0,0,7,0,9,5,0,2,6] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step184073 : Forces 13 101 12 [1,3,0,10,0,7,0,9,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184074 : Forces 13 101 12 [1,3,11,10,0,7,0,9,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step184075 : Forces 13 101 12 [1,3,0,10,11,7,0,9,5,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step271735 : Forces 13 101 13 [1,3,0,10,0,7,11,9,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271736 : Forces 13 101 13 [1,3,12,10,0,7,11,9,5,0,2,6] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step271737 : Forces 13 101 13 [1,3,0,10,12,7,11,9,5,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271738 : Forces 13 101 13 [1,3,0,10,0,7,11,9,5,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step184076 : Forces 13 101 12 [1,3,0,10,0,7,11,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step271735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271736⟩, True.intro⟩, step271737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184077 : Forces 13 101 12 [1,3,0,10,0,7,0,9,5,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115830 : Forces 13 101 11 [1,3,0,10,0,7,0,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step184073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184074⟩, True.intro⟩, step184075⟩, True.intro⟩, step184076⟩, True.intro⟩, True.intro⟩, step184077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184078 : Forces 13 101 12 [1,3,0,0,10,7,0,9,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184079 : Forces 13 101 12 [1,3,11,0,10,7,0,9,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step184080 : Forces 13 101 12 [1,3,0,11,10,7,0,9,5,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step271739 : Forces 13 101 13 [1,3,0,0,10,7,11,9,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359547 : Forces 13 101 14 [1,3,12,0,10,7,11,9,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359548 : Forces 13 101 14 [1,3,12,13,10,7,11,9,5,0,2,6] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step359549 : Forces 13 101 14 [1,3,12,0,10,7,11,9,5,13,2,6] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step271740 : Forces 13 101 13 [1,3,12,0,10,7,11,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step359547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271741 : Forces 13 101 13 [1,3,0,12,10,7,11,9,5,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271742 : Forces 13 101 13 [1,3,0,0,10,7,11,9,5,12,2,6] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step184081 : Forces 13 101 12 [1,3,0,0,10,7,11,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step271739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271740⟩, step271741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184082 : Forces 13 101 12 [1,3,0,0,10,7,0,9,5,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115831 : Forces 13 101 11 [1,3,0,0,10,7,0,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step184078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184079⟩, step184080⟩, True.intro⟩, True.intro⟩, step184081⟩, True.intro⟩, True.intro⟩, step184082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184083 : Forces 13 101 12 [1,3,0,0,0,7,10,9,5,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step184084 : Forces 13 101 12 [1,3,11,0,0,7,10,9,5,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step271743 : Forces 13 101 13 [1,3,0,11,0,7,10,9,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271744 : Forces 13 101 13 [1,3,12,11,0,7,10,9,5,0,2,6] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step271745 : Forces 13 101 13 [1,3,0,11,12,7,10,9,5,0,2,6] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271746 : Forces 13 101 13 [1,3,0,11,0,7,10,9,5,12,2,6] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step184085 : Forces 13 101 12 [1,3,0,11,0,7,10,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step271743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271744⟩, True.intro⟩, step271745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271747 : Forces 13 101 13 [1,3,0,0,11,7,10,9,5,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359550 : Forces 13 101 14 [1,3,12,0,11,7,10,9,5,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359551 : Forces 13 101 14 [1,3,12,13,11,7,10,9,5,0,2,6] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step359552 : Forces 13 101 14 [1,3,12,0,11,7,10,9,5,13,2,6] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step271748 : Forces 13 101 13 [1,3,12,0,11,7,10,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step359550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271749 : Forces 13 101 13 [1,3,0,12,11,7,10,9,5,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271750 : Forces 13 101 13 [1,3,0,0,11,7,10,9,5,12,2,6] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step184086 : Forces 13 101 12 [1,3,0,0,11,7,10,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step271747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271748⟩, step271749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184087 : Forces 13 101 12 [1,3,0,0,0,7,10,9,5,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115832 : Forces 13 101 11 [1,3,0,0,0,7,10,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step184083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184084⟩, step184085⟩, step184086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115833 : Forces 13 101 11 [1,3,0,0,0,7,0,9,5,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62724 : Forces 13 101 10 [1,3,0,0,0,7,0,9,5,0,2,6] [] Required := by
  refine splitGap ?_ step115828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115829⟩, step115830⟩, step115831⟩, True.intro⟩, step115832⟩, True.intro⟩, True.intro⟩, step115833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62725 : Forces 13 101 10 [1,3,0,0,0,7,0,0,5,9,2,6] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29490 : Forces 13 101 9 [1,3,0,0,0,7,0,0,5,0,2,6] [] Required := by
  refine splitGap ?_ step62719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62720⟩, step62721⟩, step62722⟩, True.intro⟩, step62723⟩, step62724⟩, True.intro⟩, step62725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13600 : Forces 13 101 8 [1,3,0,0,0,7,0,0,5,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29490
  decide +kernel

end Pure13L101

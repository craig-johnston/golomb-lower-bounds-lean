import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step71607 : Forces 13 101 10 [1,3,0,7,0,0,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step71608 : Forces 13 101 10 [1,3,9,7,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 9998 [(1111,p 0x3262925534cf18a40a51852882942),(370,p 0x64c5249a679a2948),(741,p 0x89e318c)] ?_
  decide +kernel

theorem step129808 : Forces 13 101 11 [1,3,0,7,9,0,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step129809 : Forces 13 101 11 [1,3,10,7,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step204614 : Forces 13 101 12 [1,3,0,7,9,10,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204615 : Forces 13 101 12 [1,3,11,7,9,10,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step295644 : Forces 13 101 13 [1,3,0,7,9,10,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295645 : Forces 13 101 13 [1,3,12,7,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step373142 : Forces 13 101 14 [1,3,0,7,9,10,11,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373143 : Forces 13 101 14 [1,3,13,7,9,10,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step373144 : Forces 13 101 14 [1,3,0,7,9,10,11,12,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295646 : Forces 13 101 13 [1,3,0,7,9,10,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step373142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373145 : Forces 13 101 14 [1,3,0,7,9,10,11,0,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373146 : Forces 13 101 14 [1,3,13,7,9,10,11,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step373147 : Forces 13 101 14 [1,3,0,7,9,10,11,13,5,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step295647 : Forces 13 101 13 [1,3,0,7,9,10,11,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step373145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204616 : Forces 13 101 12 [1,3,0,7,9,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295646⟩, True.intro⟩, step295647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204617 : Forces 13 101 12 [1,3,0,7,9,10,0,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204618 : Forces 13 101 12 [1,3,0,7,9,10,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step129810 : Forces 13 101 11 [1,3,0,7,9,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204616⟩, step204617⟩, True.intro⟩, step204618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204619 : Forces 13 101 12 [1,3,0,7,9,0,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204620 : Forces 13 101 12 [1,3,11,7,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step295648 : Forces 13 101 13 [1,3,0,7,9,11,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295649 : Forces 13 101 13 [1,3,12,7,9,11,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step295650 : Forces 13 101 13 [1,3,0,7,9,11,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295651 : Forces 13 101 13 [1,3,0,7,9,11,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204621 : Forces 13 101 12 [1,3,0,7,9,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295650⟩, True.intro⟩, step295651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204622 : Forces 13 101 12 [1,3,0,7,9,0,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204623 : Forces 13 101 12 [1,3,0,7,9,0,10,0,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129811 : Forces 13 101 11 [1,3,0,7,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204620⟩, True.intro⟩, True.intro⟩, step204621⟩, True.intro⟩, step204622⟩, True.intro⟩, step204623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204624 : Forces 13 101 12 [1,3,0,7,9,0,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204625 : Forces 13 101 12 [1,3,11,7,9,0,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295652 : Forces 13 101 13 [1,3,0,7,9,11,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295653 : Forces 13 101 13 [1,3,12,7,9,11,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295654 : Forces 13 101 13 [1,3,0,7,9,11,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295655 : Forces 13 101 13 [1,3,0,7,9,11,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204626 : Forces 13 101 12 [1,3,0,7,9,11,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295654⟩, True.intro⟩, True.intro⟩, step295655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295656 : Forces 13 101 13 [1,3,0,7,9,0,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295657 : Forces 13 101 13 [1,3,12,7,9,0,11,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295658 : Forces 13 101 13 [1,3,0,7,9,12,11,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373148 : Forces 13 101 14 [1,3,0,7,9,0,11,10,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step373149 : Forces 13 101 14 [1,3,13,7,9,0,11,10,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step373150 : Forces 13 101 14 [1,3,0,7,9,13,11,10,5,12,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step295659 : Forces 13 101 13 [1,3,0,7,9,0,11,10,5,12,6,2] [] Required := by
  refine splitGap ?_ step373148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373149⟩, True.intro⟩, True.intro⟩, step373150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204627 : Forces 13 101 12 [1,3,0,7,9,0,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295657⟩, True.intro⟩, True.intro⟩, step295658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204628 : Forces 13 101 12 [1,3,0,7,9,0,0,10,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129812 : Forces 13 101 11 [1,3,0,7,9,0,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204625⟩, True.intro⟩, True.intro⟩, step204626⟩, step204627⟩, True.intro⟩, True.intro⟩, step204628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129813 : Forces 13 101 11 [1,3,0,7,9,0,0,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step71609 : Forces 13 101 10 [1,3,0,7,9,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129809⟩, True.intro⟩, True.intro⟩, step129810⟩, step129811⟩, step129812⟩, True.intro⟩, step129813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129814 : Forces 13 101 11 [1,3,0,7,0,9,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204629 : Forces 13 101 12 [1,3,10,7,0,9,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step204630 : Forces 13 101 12 [1,3,10,7,11,9,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step204631 : Forces 13 101 12 [1,3,10,7,0,9,11,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step295660 : Forces 13 101 13 [1,3,10,7,0,9,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step295661 : Forces 13 101 13 [1,3,10,7,12,9,0,11,5,0,6,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step295662 : Forces 13 101 13 [1,3,10,7,0,9,12,11,5,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step295663 : Forces 13 101 13 [1,3,10,7,0,9,0,11,5,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step204632 : Forces 13 101 12 [1,3,10,7,0,9,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295661⟩, True.intro⟩, step295662⟩, True.intro⟩, True.intro⟩, step295663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204633 : Forces 13 101 12 [1,3,10,7,0,9,0,0,5,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step129815 : Forces 13 101 11 [1,3,10,7,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204630⟩, True.intro⟩, step204631⟩, step204632⟩, True.intro⟩, step204633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204634 : Forces 13 101 12 [1,3,0,7,10,9,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204635 : Forces 13 101 12 [1,3,11,7,10,9,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step295664 : Forces 13 101 13 [1,3,0,7,10,9,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295665 : Forces 13 101 13 [1,3,12,7,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step295666 : Forces 13 101 13 [1,3,0,7,10,9,11,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295667 : Forces 13 101 13 [1,3,0,7,10,9,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204636 : Forces 13 101 12 [1,3,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295666⟩, True.intro⟩, step295667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295668 : Forces 13 101 13 [1,3,0,7,10,9,0,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295669 : Forces 13 101 13 [1,3,12,7,10,9,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step373151 : Forces 13 101 14 [1,3,0,7,10,9,12,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373152 : Forces 13 101 14 [1,3,13,7,10,9,12,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step373153 : Forces 13 101 14 [1,3,0,7,10,9,12,11,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295670 : Forces 13 101 13 [1,3,0,7,10,9,12,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step373151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295671 : Forces 13 101 13 [1,3,0,7,10,9,0,11,5,12,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204637 : Forces 13 101 12 [1,3,0,7,10,9,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295670⟩, True.intro⟩, True.intro⟩, step295671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204638 : Forces 13 101 12 [1,3,0,7,10,9,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step129816 : Forces 13 101 11 [1,3,0,7,10,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204636⟩, step204637⟩, True.intro⟩, step204638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204639 : Forces 13 101 12 [1,3,0,7,0,9,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295672 : Forces 13 101 13 [1,3,11,7,0,9,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295673 : Forces 13 101 13 [1,3,11,7,12,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295674 : Forces 13 101 13 [1,3,11,7,0,9,10,12,5,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step295675 : Forces 13 101 13 [1,3,11,7,0,9,10,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step204640 : Forces 13 101 12 [1,3,11,7,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295673⟩, True.intro⟩, True.intro⟩, step295674⟩, True.intro⟩, step295675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295676 : Forces 13 101 13 [1,3,0,7,11,9,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295677 : Forces 13 101 13 [1,3,12,7,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step295678 : Forces 13 101 13 [1,3,0,7,11,9,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295679 : Forces 13 101 13 [1,3,0,7,11,9,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204641 : Forces 13 101 12 [1,3,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295678⟩, True.intro⟩, step295679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295680 : Forces 13 101 13 [1,3,0,7,0,9,10,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295681 : Forces 13 101 13 [1,3,12,7,0,9,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295682 : Forces 13 101 13 [1,3,0,7,12,9,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373154 : Forces 13 101 14 [1,3,0,7,0,9,10,11,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step373155 : Forces 13 101 14 [1,3,13,7,0,9,10,11,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step373156 : Forces 13 101 14 [1,3,0,7,13,9,10,11,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step295683 : Forces 13 101 13 [1,3,0,7,0,9,10,11,5,12,6,2] [] Required := by
  refine splitGap ?_ step373154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373155⟩, True.intro⟩, step373156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204642 : Forces 13 101 12 [1,3,0,7,0,9,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295681⟩, True.intro⟩, step295682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204643 : Forces 13 101 12 [1,3,0,7,0,9,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step129817 : Forces 13 101 11 [1,3,0,7,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204640⟩, True.intro⟩, step204641⟩, True.intro⟩, True.intro⟩, step204642⟩, True.intro⟩, step204643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204644 : Forces 13 101 12 [1,3,0,7,0,9,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204645 : Forces 13 101 12 [1,3,11,7,0,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295684 : Forces 13 101 13 [1,3,0,7,11,9,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295685 : Forces 13 101 13 [1,3,12,7,11,9,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295686 : Forces 13 101 13 [1,3,0,7,11,9,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step295687 : Forces 13 101 13 [1,3,0,7,11,9,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204646 : Forces 13 101 12 [1,3,0,7,11,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295686⟩, True.intro⟩, True.intro⟩, step295687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295688 : Forces 13 101 13 [1,3,0,7,0,9,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295689 : Forces 13 101 13 [1,3,12,7,0,9,11,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295690 : Forces 13 101 13 [1,3,0,7,12,9,11,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step295691 : Forces 13 101 13 [1,3,0,7,0,9,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204647 : Forces 13 101 12 [1,3,0,7,0,9,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295689⟩, True.intro⟩, step295690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204648 : Forces 13 101 12 [1,3,0,7,0,9,0,10,5,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129818 : Forces 13 101 11 [1,3,0,7,0,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204645⟩, True.intro⟩, step204646⟩, True.intro⟩, step204647⟩, True.intro⟩, True.intro⟩, step204648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204649 : Forces 13 101 12 [1,3,0,7,0,9,0,0,5,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204650 : Forces 13 101 12 [1,3,11,7,0,9,0,0,5,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step204651 : Forces 13 101 12 [1,3,0,7,11,9,0,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step295692 : Forces 13 101 13 [1,3,0,7,0,9,11,0,5,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295693 : Forces 13 101 13 [1,3,12,7,0,9,11,0,5,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step295694 : Forces 13 101 13 [1,3,0,7,12,9,11,0,5,10,6,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step295695 : Forces 13 101 13 [1,3,0,7,0,9,11,12,5,10,6,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step204652 : Forces 13 101 12 [1,3,0,7,0,9,11,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step295692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295693⟩, True.intro⟩, step295694⟩, True.intro⟩, True.intro⟩, step295695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204653 : Forces 13 101 12 [1,3,0,7,0,9,0,11,5,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step129819 : Forces 13 101 11 [1,3,0,7,0,9,0,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step204649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204650⟩, True.intro⟩, step204651⟩, True.intro⟩, step204652⟩, step204653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71610 : Forces 13 101 10 [1,3,0,7,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129815⟩, True.intro⟩, step129816⟩, True.intro⟩, step129817⟩, step129818⟩, True.intro⟩, step129819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129820 : Forces 13 101 11 [1,3,0,7,0,0,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204654 : Forces 13 101 12 [1,3,10,7,0,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step204655 : Forces 13 101 12 [1,3,10,7,11,0,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step204656 : Forces 13 101 12 [1,3,10,7,0,11,9,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step204657 : Forces 13 101 12 [1,3,10,7,0,0,9,11,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step204658 : Forces 13 101 12 [1,3,10,7,0,0,9,0,5,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step129821 : Forces 13 101 11 [1,3,10,7,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204655⟩, step204656⟩, True.intro⟩, step204657⟩, True.intro⟩, step204658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204659 : Forces 13 101 12 [1,3,0,7,10,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204660 : Forces 13 101 12 [1,3,11,7,10,0,9,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step295696 : Forces 13 101 13 [1,3,0,7,10,11,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295697 : Forces 13 101 13 [1,3,12,7,10,11,9,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step295698 : Forces 13 101 13 [1,3,0,7,10,11,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295699 : Forces 13 101 13 [1,3,0,7,10,11,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204661 : Forces 13 101 12 [1,3,0,7,10,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295698⟩, True.intro⟩, step295699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295700 : Forces 13 101 13 [1,3,0,7,10,0,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295701 : Forces 13 101 13 [1,3,12,7,10,0,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step373157 : Forces 13 101 14 [1,3,0,7,10,12,9,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373158 : Forces 13 101 14 [1,3,13,7,10,12,9,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step373159 : Forces 13 101 14 [1,3,0,7,10,12,9,11,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295702 : Forces 13 101 13 [1,3,0,7,10,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step373157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295703 : Forces 13 101 13 [1,3,0,7,10,0,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204662 : Forces 13 101 12 [1,3,0,7,10,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295701⟩, True.intro⟩, True.intro⟩, step295702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204663 : Forces 13 101 12 [1,3,0,7,10,0,9,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step129822 : Forces 13 101 11 [1,3,0,7,10,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204660⟩, True.intro⟩, True.intro⟩, step204661⟩, True.intro⟩, step204662⟩, True.intro⟩, step204663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204664 : Forces 13 101 12 [1,3,0,7,0,10,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295704 : Forces 13 101 13 [1,3,11,7,0,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295705 : Forces 13 101 13 [1,3,11,7,12,10,9,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295706 : Forces 13 101 13 [1,3,11,7,0,10,9,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step295707 : Forces 13 101 13 [1,3,11,7,0,10,9,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step204665 : Forces 13 101 12 [1,3,11,7,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295705⟩, True.intro⟩, True.intro⟩, step295706⟩, True.intro⟩, step295707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295708 : Forces 13 101 13 [1,3,0,7,11,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295709 : Forces 13 101 13 [1,3,12,7,11,10,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step295710 : Forces 13 101 13 [1,3,0,7,11,10,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step295711 : Forces 13 101 13 [1,3,0,7,11,10,9,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204666 : Forces 13 101 12 [1,3,0,7,11,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step295708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295710⟩, True.intro⟩, step295711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295712 : Forces 13 101 13 [1,3,0,7,0,10,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295713 : Forces 13 101 13 [1,3,12,7,0,10,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295714 : Forces 13 101 13 [1,3,0,7,12,10,9,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step295715 : Forces 13 101 13 [1,3,0,7,0,10,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204667 : Forces 13 101 12 [1,3,0,7,0,10,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step295712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295713⟩, True.intro⟩, step295714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204668 : Forces 13 101 12 [1,3,0,7,0,10,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step129823 : Forces 13 101 11 [1,3,0,7,0,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204665⟩, True.intro⟩, step204666⟩, True.intro⟩, True.intro⟩, step204667⟩, True.intro⟩, step204668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204669 : Forces 13 101 12 [1,3,0,7,0,0,9,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204670 : Forces 13 101 12 [1,3,11,7,0,0,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295716 : Forces 13 101 13 [1,3,0,7,11,0,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295717 : Forces 13 101 13 [1,3,12,7,11,0,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373160 : Forces 13 101 14 [1,3,0,7,11,12,9,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373161 : Forces 13 101 14 [1,3,13,7,11,12,9,10,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step373162 : Forces 13 101 14 [1,3,0,7,11,12,9,10,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295718 : Forces 13 101 13 [1,3,0,7,11,12,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295719 : Forces 13 101 13 [1,3,0,7,11,0,9,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204671 : Forces 13 101 12 [1,3,0,7,11,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295717⟩, True.intro⟩, True.intro⟩, step295718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295720 : Forces 13 101 13 [1,3,0,7,0,11,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295721 : Forces 13 101 13 [1,3,12,7,0,11,9,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295722 : Forces 13 101 13 [1,3,0,7,12,11,9,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step295723 : Forces 13 101 13 [1,3,0,7,0,11,9,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204672 : Forces 13 101 12 [1,3,0,7,0,11,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step295720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295721⟩, True.intro⟩, step295722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204673 : Forces 13 101 12 [1,3,0,7,0,0,9,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129824 : Forces 13 101 11 [1,3,0,7,0,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204670⟩, True.intro⟩, step204671⟩, step204672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204674 : Forces 13 101 12 [1,3,0,7,0,0,9,0,5,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204675 : Forces 13 101 12 [1,3,11,7,0,0,9,0,5,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step204676 : Forces 13 101 12 [1,3,0,7,11,0,9,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step295724 : Forces 13 101 13 [1,3,0,7,0,11,9,0,5,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295725 : Forces 13 101 13 [1,3,12,7,0,11,9,0,5,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step295726 : Forces 13 101 13 [1,3,0,7,12,11,9,0,5,10,6,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step295727 : Forces 13 101 13 [1,3,0,7,0,11,9,12,5,10,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step204677 : Forces 13 101 12 [1,3,0,7,0,11,9,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step295724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295725⟩, True.intro⟩, step295726⟩, True.intro⟩, True.intro⟩, step295727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204678 : Forces 13 101 12 [1,3,0,7,0,0,9,11,5,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step129825 : Forces 13 101 11 [1,3,0,7,0,0,9,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step204674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204675⟩, True.intro⟩, step204676⟩, step204677⟩, True.intro⟩, step204678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71611 : Forces 13 101 10 [1,3,0,7,0,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129821⟩, True.intro⟩, step129822⟩, step129823⟩, True.intro⟩, step129824⟩, True.intro⟩, step129825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129826 : Forces 13 101 11 [1,3,0,7,0,0,0,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step129827 : Forces 13 101 11 [1,3,10,7,0,0,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step204679 : Forces 13 101 12 [1,3,0,7,10,0,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204680 : Forces 13 101 12 [1,3,11,7,10,0,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295728 : Forces 13 101 13 [1,3,0,7,10,11,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373163 : Forces 13 101 14 [1,3,12,7,10,11,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step373164 : Forces 13 101 14 [1,3,12,7,10,11,13,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step373165 : Forces 13 101 14 [1,3,12,7,10,11,0,9,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step295729 : Forces 13 101 13 [1,3,12,7,10,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373164⟩, True.intro⟩, True.intro⟩, step373165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295730 : Forces 13 101 13 [1,3,0,7,10,11,12,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step295731 : Forces 13 101 13 [1,3,0,7,10,11,0,9,5,12,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204681 : Forces 13 101 12 [1,3,0,7,10,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295730⟩, True.intro⟩, True.intro⟩, step295731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295732 : Forces 13 101 13 [1,3,0,7,10,0,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373166 : Forces 13 101 14 [1,3,12,7,10,0,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step373167 : Forces 13 101 14 [1,3,12,7,10,13,11,9,5,0,6,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step373168 : Forces 13 101 14 [1,3,12,7,10,0,11,9,5,13,6,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step295733 : Forces 13 101 13 [1,3,12,7,10,0,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373169 : Forces 13 101 14 [1,3,0,7,10,12,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373170 : Forces 13 101 14 [1,3,13,7,10,12,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step373171 : Forces 13 101 14 [1,3,0,7,10,12,11,9,5,13,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step295734 : Forces 13 101 13 [1,3,0,7,10,12,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295735 : Forces 13 101 13 [1,3,0,7,10,0,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204682 : Forces 13 101 12 [1,3,0,7,10,0,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295733⟩, True.intro⟩, True.intro⟩, step295734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204683 : Forces 13 101 12 [1,3,0,7,10,0,0,9,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step129828 : Forces 13 101 11 [1,3,0,7,10,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204680⟩, True.intro⟩, True.intro⟩, step204681⟩, step204682⟩, True.intro⟩, True.intro⟩, step204683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204684 : Forces 13 101 12 [1,3,0,7,0,10,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204685 : Forces 13 101 12 [1,3,11,7,0,10,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295736 : Forces 13 101 13 [1,3,0,7,11,10,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373172 : Forces 13 101 14 [1,3,12,7,11,10,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step373173 : Forces 13 101 14 [1,3,12,7,11,10,13,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step373174 : Forces 13 101 14 [1,3,12,7,11,10,0,9,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step295737 : Forces 13 101 13 [1,3,12,7,11,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373173⟩, True.intro⟩, True.intro⟩, step373174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295738 : Forces 13 101 13 [1,3,0,7,11,10,12,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step295739 : Forces 13 101 13 [1,3,0,7,11,10,0,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204686 : Forces 13 101 12 [1,3,0,7,11,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295738⟩, True.intro⟩, True.intro⟩, step295739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295740 : Forces 13 101 13 [1,3,0,7,0,10,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373175 : Forces 13 101 14 [1,3,12,7,0,10,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step373176 : Forces 13 101 14 [1,3,12,7,13,10,11,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step373177 : Forces 13 101 14 [1,3,12,7,0,10,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295741 : Forces 13 101 13 [1,3,12,7,0,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373178 : Forces 13 101 14 [1,3,0,7,12,10,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373179 : Forces 13 101 14 [1,3,13,7,12,10,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step373180 : Forces 13 101 14 [1,3,0,7,12,10,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step295742 : Forces 13 101 13 [1,3,0,7,12,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295743 : Forces 13 101 13 [1,3,0,7,0,10,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204687 : Forces 13 101 12 [1,3,0,7,0,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295741⟩, True.intro⟩, step295742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204688 : Forces 13 101 12 [1,3,0,7,0,10,0,9,5,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129829 : Forces 13 101 11 [1,3,0,7,0,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204685⟩, True.intro⟩, step204686⟩, True.intro⟩, step204687⟩, True.intro⟩, True.intro⟩, step204688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204689 : Forces 13 101 12 [1,3,0,7,0,0,10,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204690 : Forces 13 101 12 [1,3,11,7,0,0,10,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295744 : Forces 13 101 13 [1,3,0,7,11,0,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295745 : Forces 13 101 13 [1,3,12,7,11,0,10,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step373181 : Forces 13 101 14 [1,3,0,7,11,12,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373182 : Forces 13 101 14 [1,3,13,7,11,12,10,9,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step373183 : Forces 13 101 14 [1,3,0,7,11,12,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step295746 : Forces 13 101 13 [1,3,0,7,11,12,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295747 : Forces 13 101 13 [1,3,0,7,11,0,10,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204691 : Forces 13 101 12 [1,3,0,7,11,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295745⟩, True.intro⟩, True.intro⟩, step295746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295748 : Forces 13 101 13 [1,3,0,7,0,11,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295749 : Forces 13 101 13 [1,3,12,7,0,11,10,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step295750 : Forces 13 101 13 [1,3,0,7,12,11,10,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step295751 : Forces 13 101 13 [1,3,0,7,0,11,10,9,5,12,6,2] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step204692 : Forces 13 101 12 [1,3,0,7,0,11,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295749⟩, True.intro⟩, step295750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204693 : Forces 13 101 12 [1,3,0,7,0,0,10,9,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129830 : Forces 13 101 11 [1,3,0,7,0,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204690⟩, True.intro⟩, step204691⟩, step204692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129831 : Forces 13 101 11 [1,3,0,7,0,0,0,9,5,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step71612 : Forces 13 101 10 [1,3,0,7,0,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step129826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129827⟩, True.intro⟩, step129828⟩, step129829⟩, step129830⟩, True.intro⟩, True.intro⟩, step129831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129832 : Forces 13 101 11 [1,3,0,7,0,0,0,0,5,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step129833 : Forces 13 101 11 [1,3,10,7,0,0,0,0,5,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step129834 : Forces 13 101 11 [1,3,0,7,10,0,0,0,5,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step204694 : Forces 13 101 12 [1,3,0,7,0,10,0,0,5,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204695 : Forces 13 101 12 [1,3,11,7,0,10,0,0,5,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step295752 : Forces 13 101 13 [1,3,0,7,11,10,0,0,5,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step295753 : Forces 13 101 13 [1,3,12,7,11,10,0,0,5,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step295754 : Forces 13 101 13 [1,3,0,7,11,10,12,0,5,9,6,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step295755 : Forces 13 101 13 [1,3,0,7,11,10,0,12,5,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step204696 : Forces 13 101 12 [1,3,0,7,11,10,0,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step295752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295754⟩, step295755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295756 : Forces 13 101 13 [1,3,0,7,0,10,11,0,5,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295757 : Forces 13 101 13 [1,3,12,7,0,10,11,0,5,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step295758 : Forces 13 101 13 [1,3,0,7,12,10,11,0,5,9,6,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step295759 : Forces 13 101 13 [1,3,0,7,0,10,11,12,5,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step204697 : Forces 13 101 12 [1,3,0,7,0,10,11,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step295756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295757⟩, True.intro⟩, step295758⟩, True.intro⟩, True.intro⟩, step295759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204698 : Forces 13 101 12 [1,3,0,7,0,10,0,11,5,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step129835 : Forces 13 101 11 [1,3,0,7,0,10,0,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step204694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204695⟩, True.intro⟩, step204696⟩, True.intro⟩, step204697⟩, step204698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204699 : Forces 13 101 12 [1,3,0,7,0,0,10,0,5,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204700 : Forces 13 101 12 [1,3,11,7,0,0,10,0,5,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step295760 : Forces 13 101 13 [1,3,0,7,11,0,10,0,5,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step295761 : Forces 13 101 13 [1,3,12,7,11,0,10,0,5,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step295762 : Forces 13 101 13 [1,3,0,7,11,12,10,0,5,9,6,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step295763 : Forces 13 101 13 [1,3,0,7,11,0,10,12,5,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step204701 : Forces 13 101 12 [1,3,0,7,11,0,10,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step295760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295761⟩, True.intro⟩, True.intro⟩, step295762⟩, True.intro⟩, step295763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295764 : Forces 13 101 13 [1,3,0,7,0,11,10,0,5,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295765 : Forces 13 101 13 [1,3,12,7,0,11,10,0,5,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step373184 : Forces 13 101 14 [1,3,0,7,12,11,10,0,5,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373185 : Forces 13 101 14 [1,3,13,7,12,11,10,0,5,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step373186 : Forces 13 101 14 [1,3,0,7,12,11,10,13,5,9,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step295766 : Forces 13 101 13 [1,3,0,7,12,11,10,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step373184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295767 : Forces 13 101 13 [1,3,0,7,0,11,10,12,5,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step204702 : Forces 13 101 12 [1,3,0,7,0,11,10,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step295764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295765⟩, True.intro⟩, step295766⟩, True.intro⟩, True.intro⟩, step295767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204703 : Forces 13 101 12 [1,3,0,7,0,0,10,11,5,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step129836 : Forces 13 101 11 [1,3,0,7,0,0,10,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step204699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204700⟩, True.intro⟩, step204701⟩, step204702⟩, True.intro⟩, step204703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129837 : Forces 13 101 11 [1,3,0,7,0,0,0,10,5,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step71613 : Forces 13 101 10 [1,3,0,7,0,0,0,0,5,9,6,2] [] Required := by
  refine splitGap ?_ step129832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129833⟩, True.intro⟩, step129834⟩, step129835⟩, step129836⟩, step129837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33335 : Forces 13 101 9 [1,3,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step71607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71608⟩, True.intro⟩, step71609⟩, step71610⟩, step71611⟩, step71612⟩, True.intro⟩, step71613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14693 : Forces 13 101 8 [1,3,0,7,0,0,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33335
  decide +kernel

end Pure13L101

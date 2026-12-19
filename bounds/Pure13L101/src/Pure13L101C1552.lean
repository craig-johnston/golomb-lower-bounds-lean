import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step86993 : Forces 13 101 10 [1,6,0,4,0,0,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step86994 : Forces 13 101 10 [1,6,9,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step148736 : Forces 13 101 11 [1,6,0,4,9,0,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step148737 : Forces 13 101 11 [1,6,10,4,9,0,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step226614 : Forces 13 101 12 [1,6,0,4,9,10,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226615 : Forces 13 101 12 [1,6,11,4,9,10,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step319573 : Forces 13 101 13 [1,6,0,4,9,10,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319574 : Forces 13 101 13 [1,6,12,4,9,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step319575 : Forces 13 101 13 [1,6,0,4,9,10,11,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step319576 : Forces 13 101 13 [1,6,0,4,9,10,11,0,8,12,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step226616 : Forces 13 101 12 [1,6,0,4,9,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319575⟩, True.intro⟩, step319576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226617 : Forces 13 101 12 [1,6,0,4,9,10,0,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step226618 : Forces 13 101 12 [1,6,0,4,9,10,0,0,8,11,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148738 : Forces 13 101 11 [1,6,0,4,9,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226616⟩, step226617⟩, True.intro⟩, step226618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226619 : Forces 13 101 12 [1,6,0,4,9,0,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226620 : Forces 13 101 12 [1,6,11,4,9,0,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step319577 : Forces 13 101 13 [1,6,0,4,9,11,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319578 : Forces 13 101 13 [1,6,12,4,9,11,10,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step319579 : Forces 13 101 13 [1,6,0,4,9,11,10,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step319580 : Forces 13 101 13 [1,6,0,4,9,11,10,0,8,12,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step226621 : Forces 13 101 12 [1,6,0,4,9,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319579⟩, True.intro⟩, step319580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319581 : Forces 13 101 13 [1,6,0,4,9,0,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319582 : Forces 13 101 13 [1,6,12,4,9,0,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319583 : Forces 13 101 13 [1,6,0,4,9,12,10,11,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424890 : Forces 13 101 15 [1,6,0,4,9,0,10,11,8,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424891 : Forces 13 101 15 [1,6,14,4,9,0,10,11,8,12,3,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step424892 : Forces 13 101 15 [1,6,0,4,9,14,10,11,8,12,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step388262 : Forces 13 101 14 [1,6,0,4,9,0,10,11,8,12,3,2] [] Required := by
  refine splitGap ?_ step424890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424891⟩, True.intro⟩, True.intro⟩, step424892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319584 : Forces 13 101 13 [1,6,0,4,9,0,10,11,8,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388262
  decide +kernel

theorem step226622 : Forces 13 101 12 [1,6,0,4,9,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step319581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319582⟩, True.intro⟩, True.intro⟩, step319583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319585 : Forces 13 101 13 [1,6,0,4,9,0,10,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step319586 : Forces 13 101 13 [1,6,12,4,9,0,10,0,8,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319587 : Forces 13 101 13 [1,6,0,4,9,12,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step319588 : Forces 13 101 13 [1,6,0,4,9,0,10,12,8,11,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step226623 : Forces 13 101 12 [1,6,0,4,9,0,10,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step319585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319586⟩, True.intro⟩, True.intro⟩, step319587⟩, True.intro⟩, step319588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148739 : Forces 13 101 11 [1,6,0,4,9,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226620⟩, True.intro⟩, True.intro⟩, step226621⟩, True.intro⟩, step226622⟩, True.intro⟩, step226623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226624 : Forces 13 101 12 [1,6,0,4,9,0,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step226625 : Forces 13 101 12 [1,6,11,4,9,0,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step319589 : Forces 13 101 13 [1,6,0,4,9,11,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319590 : Forces 13 101 13 [1,6,12,4,9,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step424893 : Forces 13 101 15 [1,6,0,4,9,11,12,10,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step424894 : Forces 13 101 15 [1,6,14,4,9,11,12,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step424895 : Forces 13 101 15 [1,6,0,4,9,11,12,10,8,14,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step388263 : Forces 13 101 14 [1,6,0,4,9,11,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step424893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319591 : Forces 13 101 13 [1,6,0,4,9,11,12,10,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388263
  decide +kernel

theorem step319592 : Forces 13 101 13 [1,6,0,4,9,11,0,10,8,12,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step226626 : Forces 13 101 12 [1,6,0,4,9,11,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step319589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319591⟩, True.intro⟩, True.intro⟩, step319592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319593 : Forces 13 101 13 [1,6,0,4,9,0,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319594 : Forces 13 101 13 [1,6,12,4,9,0,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319595 : Forces 13 101 13 [1,6,0,4,9,12,11,10,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424896 : Forces 13 101 15 [1,6,0,4,9,0,11,10,8,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step424897 : Forces 13 101 15 [1,6,14,4,9,0,11,10,8,12,3,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step424898 : Forces 13 101 15 [1,6,0,4,9,14,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step388264 : Forces 13 101 14 [1,6,0,4,9,0,11,10,8,12,3,2] [] Required := by
  refine splitGap ?_ step424896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424897⟩, True.intro⟩, True.intro⟩, step424898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319596 : Forces 13 101 13 [1,6,0,4,9,0,11,10,8,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388264
  decide +kernel

theorem step226627 : Forces 13 101 12 [1,6,0,4,9,0,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step319593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319594⟩, True.intro⟩, True.intro⟩, step319595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226628 : Forces 13 101 12 [1,6,0,4,9,0,0,10,8,11,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step148740 : Forces 13 101 11 [1,6,0,4,9,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step226624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226625⟩, True.intro⟩, True.intro⟩, step226626⟩, step226627⟩, True.intro⟩, True.intro⟩, step226628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148741 : Forces 13 101 11 [1,6,0,4,9,0,0,0,8,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step86995 : Forces 13 101 10 [1,6,0,4,9,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step148736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148737⟩, True.intro⟩, True.intro⟩, step148738⟩, step148739⟩, step148740⟩, True.intro⟩, step148741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148742 : Forces 13 101 11 [1,6,0,4,0,9,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226629 : Forces 13 101 12 [1,6,10,4,0,9,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step226630 : Forces 13 101 12 [1,6,10,4,11,9,0,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step226631 : Forces 13 101 12 [1,6,10,4,0,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step319597 : Forces 13 101 13 [1,6,10,4,0,9,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step319598 : Forces 13 101 13 [1,6,10,4,12,9,0,11,8,0,3,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step319599 : Forces 13 101 13 [1,6,10,4,0,9,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step319600 : Forces 13 101 13 [1,6,10,4,0,9,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step226632 : Forces 13 101 12 [1,6,10,4,0,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step319597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319598⟩, True.intro⟩, step319599⟩, True.intro⟩, True.intro⟩, step319600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226633 : Forces 13 101 12 [1,6,10,4,0,9,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step148743 : Forces 13 101 11 [1,6,10,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226630⟩, True.intro⟩, step226631⟩, step226632⟩, True.intro⟩, step226633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226634 : Forces 13 101 12 [1,6,0,4,10,9,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step226635 : Forces 13 101 12 [1,6,11,4,10,9,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step319601 : Forces 13 101 13 [1,6,0,4,10,9,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319602 : Forces 13 101 13 [1,6,12,4,10,9,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step319603 : Forces 13 101 13 [1,6,0,4,10,9,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step319604 : Forces 13 101 13 [1,6,0,4,10,9,11,0,8,12,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step226636 : Forces 13 101 12 [1,6,0,4,10,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319603⟩, True.intro⟩, step319604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226637 : Forces 13 101 12 [1,6,0,4,10,9,0,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step226638 : Forces 13 101 12 [1,6,0,4,10,9,0,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148744 : Forces 13 101 11 [1,6,0,4,10,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226636⟩, step226637⟩, True.intro⟩, step226638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226639 : Forces 13 101 12 [1,6,0,4,0,9,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step319605 : Forces 13 101 13 [1,6,11,4,0,9,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step319606 : Forces 13 101 13 [1,6,11,4,12,9,10,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step319607 : Forces 13 101 13 [1,6,11,4,0,9,10,12,8,0,3,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step319608 : Forces 13 101 13 [1,6,11,4,0,9,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226640 : Forces 13 101 12 [1,6,11,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319606⟩, True.intro⟩, True.intro⟩, step319607⟩, True.intro⟩, step319608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319609 : Forces 13 101 13 [1,6,0,4,11,9,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319610 : Forces 13 101 13 [1,6,12,4,11,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319611 : Forces 13 101 13 [1,6,0,4,11,9,10,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step319612 : Forces 13 101 13 [1,6,0,4,11,9,10,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226641 : Forces 13 101 12 [1,6,0,4,11,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319611⟩, True.intro⟩, step319612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226642 : Forces 13 101 12 [1,6,0,4,0,9,10,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step226643 : Forces 13 101 12 [1,6,0,4,0,9,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148745 : Forces 13 101 11 [1,6,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226640⟩, True.intro⟩, step226641⟩, True.intro⟩, True.intro⟩, step226642⟩, True.intro⟩, step226643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226644 : Forces 13 101 12 [1,6,0,4,0,9,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226645 : Forces 13 101 12 [1,6,11,4,0,9,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step319613 : Forces 13 101 13 [1,6,0,4,11,9,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319614 : Forces 13 101 13 [1,6,12,4,11,9,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step388265 : Forces 13 101 14 [1,6,0,4,11,9,12,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388266 : Forces 13 101 14 [1,6,13,4,11,9,12,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step388267 : Forces 13 101 14 [1,6,0,4,11,9,12,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step319615 : Forces 13 101 13 [1,6,0,4,11,9,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step388265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319616 : Forces 13 101 13 [1,6,0,4,11,9,0,10,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226646 : Forces 13 101 12 [1,6,0,4,11,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step319613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319615⟩, True.intro⟩, True.intro⟩, step319616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319617 : Forces 13 101 13 [1,6,0,4,0,9,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319618 : Forces 13 101 13 [1,6,12,4,0,9,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319619 : Forces 13 101 13 [1,6,0,4,12,9,11,10,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step319620 : Forces 13 101 13 [1,6,0,4,0,9,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step226647 : Forces 13 101 12 [1,6,0,4,0,9,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step319617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319618⟩, True.intro⟩, step319619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319621 : Forces 13 101 13 [1,6,0,4,0,9,0,10,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step319622 : Forces 13 101 13 [1,6,12,4,0,9,0,10,8,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step319623 : Forces 13 101 13 [1,6,0,4,12,9,0,10,8,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319624 : Forces 13 101 13 [1,6,0,4,0,9,12,10,8,11,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step226648 : Forces 13 101 12 [1,6,0,4,0,9,0,10,8,11,3,2] [] Required := by
  refine splitGap ?_ step319621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319622⟩, True.intro⟩, step319623⟩, True.intro⟩, step319624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148746 : Forces 13 101 11 [1,6,0,4,0,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step226644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226645⟩, True.intro⟩, step226646⟩, True.intro⟩, step226647⟩, True.intro⟩, True.intro⟩, step226648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226649 : Forces 13 101 12 [1,6,0,4,0,9,0,0,8,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226650 : Forces 13 101 12 [1,6,11,4,0,9,0,0,8,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226651 : Forces 13 101 12 [1,6,0,4,11,9,0,0,8,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319625 : Forces 13 101 13 [1,6,0,4,0,9,11,0,8,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319626 : Forces 13 101 13 [1,6,12,4,0,9,11,0,8,10,3,2] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step319627 : Forces 13 101 13 [1,6,0,4,12,9,11,0,8,10,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step319628 : Forces 13 101 13 [1,6,0,4,0,9,11,12,8,10,3,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step226652 : Forces 13 101 12 [1,6,0,4,0,9,11,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step319625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319626⟩, True.intro⟩, step319627⟩, True.intro⟩, True.intro⟩, step319628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226653 : Forces 13 101 12 [1,6,0,4,0,9,0,11,8,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step148747 : Forces 13 101 11 [1,6,0,4,0,9,0,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step226649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226650⟩, True.intro⟩, step226651⟩, True.intro⟩, step226652⟩, step226653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86996 : Forces 13 101 10 [1,6,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step148742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148743⟩, True.intro⟩, step148744⟩, True.intro⟩, step148745⟩, step148746⟩, True.intro⟩, step148747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148748 : Forces 13 101 11 [1,6,0,4,0,0,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step226654 : Forces 13 101 12 [1,6,10,4,0,0,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step226655 : Forces 13 101 12 [1,6,10,4,11,0,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step226656 : Forces 13 101 12 [1,6,10,4,0,11,9,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step226657 : Forces 13 101 12 [1,6,10,4,0,0,9,11,8,0,3,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step226658 : Forces 13 101 12 [1,6,10,4,0,0,9,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step148749 : Forces 13 101 11 [1,6,10,4,0,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226655⟩, step226656⟩, True.intro⟩, step226657⟩, True.intro⟩, step226658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226659 : Forces 13 101 12 [1,6,0,4,10,0,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step226660 : Forces 13 101 12 [1,6,11,4,10,0,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step319629 : Forces 13 101 13 [1,6,0,4,10,11,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319630 : Forces 13 101 13 [1,6,12,4,10,11,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step319631 : Forces 13 101 13 [1,6,0,4,10,11,9,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step319632 : Forces 13 101 13 [1,6,0,4,10,11,9,0,8,12,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step226661 : Forces 13 101 12 [1,6,0,4,10,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319631⟩, True.intro⟩, step319632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319633 : Forces 13 101 13 [1,6,0,4,10,0,9,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319634 : Forces 13 101 13 [1,6,12,4,10,0,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step388268 : Forces 13 101 14 [1,6,0,4,10,12,9,11,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388269 : Forces 13 101 14 [1,6,13,4,10,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388270 : Forces 13 101 14 [1,6,0,4,10,12,9,11,8,13,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step319635 : Forces 13 101 13 [1,6,0,4,10,12,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step388268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319636 : Forces 13 101 13 [1,6,0,4,10,0,9,11,8,12,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step226662 : Forces 13 101 12 [1,6,0,4,10,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step319633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319634⟩, True.intro⟩, True.intro⟩, step319635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226663 : Forces 13 101 12 [1,6,0,4,10,0,9,0,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148750 : Forces 13 101 11 [1,6,0,4,10,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226660⟩, True.intro⟩, True.intro⟩, step226661⟩, True.intro⟩, step226662⟩, True.intro⟩, step226663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226664 : Forces 13 101 12 [1,6,0,4,0,10,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step319637 : Forces 13 101 13 [1,6,11,4,0,10,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step319638 : Forces 13 101 13 [1,6,11,4,12,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 6 22 ?_
  decide +kernel

theorem step319639 : Forces 13 101 13 [1,6,11,4,0,10,9,12,8,0,3,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step319640 : Forces 13 101 13 [1,6,11,4,0,10,9,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step226665 : Forces 13 101 12 [1,6,11,4,0,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319638⟩, True.intro⟩, True.intro⟩, step319639⟩, True.intro⟩, step319640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319641 : Forces 13 101 13 [1,6,0,4,11,10,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step319642 : Forces 13 101 13 [1,6,12,4,11,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319643 : Forces 13 101 13 [1,6,0,4,11,10,9,12,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step319644 : Forces 13 101 13 [1,6,0,4,11,10,9,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226666 : Forces 13 101 12 [1,6,0,4,11,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step319641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319643⟩, True.intro⟩, step319644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226667 : Forces 13 101 12 [1,6,0,4,0,10,9,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step226668 : Forces 13 101 12 [1,6,0,4,0,10,9,0,8,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148751 : Forces 13 101 11 [1,6,0,4,0,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step226664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226665⟩, True.intro⟩, step226666⟩, True.intro⟩, True.intro⟩, step226667⟩, True.intro⟩, step226668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226669 : Forces 13 101 12 [1,6,0,4,0,0,9,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step226670 : Forces 13 101 12 [1,6,11,4,0,0,9,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step319645 : Forces 13 101 13 [1,6,0,4,11,0,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319646 : Forces 13 101 13 [1,6,12,4,11,0,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319647 : Forces 13 101 13 [1,6,0,4,11,12,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319648 : Forces 13 101 13 [1,6,0,4,11,0,9,10,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step226671 : Forces 13 101 12 [1,6,0,4,11,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step319645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319646⟩, True.intro⟩, True.intro⟩, step319647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319649 : Forces 13 101 13 [1,6,0,4,0,11,9,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319650 : Forces 13 101 13 [1,6,12,4,0,11,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319651 : Forces 13 101 13 [1,6,0,4,12,11,9,10,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319652 : Forces 13 101 13 [1,6,0,4,0,11,9,10,8,12,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step226672 : Forces 13 101 12 [1,6,0,4,0,11,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step319649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319650⟩, True.intro⟩, step319651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226673 : Forces 13 101 12 [1,6,0,4,0,0,9,10,8,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148752 : Forces 13 101 11 [1,6,0,4,0,0,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step226669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226670⟩, True.intro⟩, step226671⟩, step226672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226674 : Forces 13 101 12 [1,6,0,4,0,0,9,0,8,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step226675 : Forces 13 101 12 [1,6,11,4,0,0,9,0,8,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step226676 : Forces 13 101 12 [1,6,0,4,11,0,9,0,8,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step319653 : Forces 13 101 13 [1,6,0,4,0,11,9,0,8,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step319654 : Forces 13 101 13 [1,6,12,4,0,11,9,0,8,10,3,2] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step319655 : Forces 13 101 13 [1,6,0,4,12,11,9,0,8,10,3,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step319656 : Forces 13 101 13 [1,6,0,4,0,11,9,12,8,10,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step226677 : Forces 13 101 12 [1,6,0,4,0,11,9,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step319653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319654⟩, True.intro⟩, step319655⟩, True.intro⟩, True.intro⟩, step319656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226678 : Forces 13 101 12 [1,6,0,4,0,0,9,11,8,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step148753 : Forces 13 101 11 [1,6,0,4,0,0,9,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step226674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226675⟩, True.intro⟩, step226676⟩, step226677⟩, True.intro⟩, step226678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86997 : Forces 13 101 10 [1,6,0,4,0,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step148748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148749⟩, True.intro⟩, step148750⟩, step148751⟩, True.intro⟩, step148752⟩, True.intro⟩, step148753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148754 : Forces 13 101 11 [1,6,0,4,0,0,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step148755 : Forces 13 101 11 [1,6,10,4,0,0,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step226679 : Forces 13 101 12 [1,6,0,4,10,0,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step226680 : Forces 13 101 12 [1,6,11,4,10,0,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step319657 : Forces 13 101 13 [1,6,0,4,10,11,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step319658 : Forces 13 101 13 [1,6,12,4,10,11,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step319659 : Forces 13 101 13 [1,6,0,4,10,11,12,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step319660 : Forces 13 101 13 [1,6,0,4,10,11,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226681 : Forces 13 101 12 [1,6,0,4,10,11,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step319657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319659⟩, True.intro⟩, True.intro⟩, step319660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319661 : Forces 13 101 13 [1,6,0,4,10,0,11,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388271 : Forces 13 101 14 [1,6,12,4,10,0,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step388272 : Forces 13 101 14 [1,6,12,4,10,13,11,9,8,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step388273 : Forces 13 101 14 [1,6,12,4,10,0,11,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step319662 : Forces 13 101 13 [1,6,12,4,10,0,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step388271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388274 : Forces 13 101 14 [1,6,0,4,10,12,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388275 : Forces 13 101 14 [1,6,13,4,10,12,11,9,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388276 : Forces 13 101 14 [1,6,0,4,10,12,11,9,8,13,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step319663 : Forces 13 101 13 [1,6,0,4,10,12,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step388274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319664 : Forces 13 101 13 [1,6,0,4,10,0,11,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226682 : Forces 13 101 12 [1,6,0,4,10,0,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step319661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319662⟩, True.intro⟩, True.intro⟩, step319663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226683 : Forces 13 101 12 [1,6,0,4,10,0,0,9,8,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148756 : Forces 13 101 11 [1,6,0,4,10,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step226679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226680⟩, True.intro⟩, True.intro⟩, step226681⟩, step226682⟩, True.intro⟩, True.intro⟩, step226683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226684 : Forces 13 101 12 [1,6,0,4,0,10,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step226685 : Forces 13 101 12 [1,6,11,4,0,10,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step319665 : Forces 13 101 13 [1,6,0,4,11,10,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step388277 : Forces 13 101 14 [1,6,12,4,11,10,0,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step388278 : Forces 13 101 14 [1,6,12,4,11,10,13,9,8,0,3,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step388279 : Forces 13 101 14 [1,6,12,4,11,10,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step319666 : Forces 13 101 13 [1,6,12,4,11,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step388277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388278⟩, True.intro⟩, True.intro⟩, step388279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319667 : Forces 13 101 13 [1,6,0,4,11,10,12,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step319668 : Forces 13 101 13 [1,6,0,4,11,10,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226686 : Forces 13 101 12 [1,6,0,4,11,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step319665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319667⟩, True.intro⟩, True.intro⟩, step319668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319669 : Forces 13 101 13 [1,6,0,4,0,10,11,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step388280 : Forces 13 101 14 [1,6,12,4,0,10,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388281 : Forces 13 101 14 [1,6,12,4,13,10,11,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step388282 : Forces 13 101 14 [1,6,12,4,0,10,11,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step319670 : Forces 13 101 13 [1,6,12,4,0,10,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step388280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388283 : Forces 13 101 14 [1,6,0,4,12,10,11,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388284 : Forces 13 101 14 [1,6,13,4,12,10,11,9,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388285 : Forces 13 101 14 [1,6,0,4,12,10,11,9,8,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step319671 : Forces 13 101 13 [1,6,0,4,12,10,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step388283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319672 : Forces 13 101 13 [1,6,0,4,0,10,11,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226687 : Forces 13 101 12 [1,6,0,4,0,10,11,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step319669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319670⟩, True.intro⟩, step319671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226688 : Forces 13 101 12 [1,6,0,4,0,10,0,9,8,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step148757 : Forces 13 101 11 [1,6,0,4,0,10,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step226684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226685⟩, True.intro⟩, step226686⟩, True.intro⟩, step226687⟩, True.intro⟩, True.intro⟩, step226688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226689 : Forces 13 101 12 [1,6,0,4,0,0,10,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step226690 : Forces 13 101 12 [1,6,11,4,0,0,10,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step319673 : Forces 13 101 13 [1,6,0,4,11,0,10,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step319674 : Forces 13 101 13 [1,6,12,4,11,0,10,9,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step319675 : Forces 13 101 13 [1,6,0,4,11,12,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319676 : Forces 13 101 13 [1,6,0,4,11,0,10,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226691 : Forces 13 101 12 [1,6,0,4,11,0,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step319673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319674⟩, True.intro⟩, True.intro⟩, step319675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319677 : Forces 13 101 13 [1,6,0,4,0,11,10,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step319678 : Forces 13 101 13 [1,6,12,4,0,11,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step319679 : Forces 13 101 13 [1,6,0,4,12,11,10,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step319680 : Forces 13 101 13 [1,6,0,4,0,11,10,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226692 : Forces 13 101 12 [1,6,0,4,0,11,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step319677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step319678⟩, True.intro⟩, step319679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226693 : Forces 13 101 12 [1,6,0,4,0,0,10,9,8,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step148758 : Forces 13 101 11 [1,6,0,4,0,0,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step226689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step226690⟩, True.intro⟩, step226691⟩, step226692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148759 : Forces 13 101 11 [1,6,0,4,0,0,0,9,8,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step86998 : Forces 13 101 10 [1,6,0,4,0,0,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step148754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148755⟩, True.intro⟩, step148756⟩, step148757⟩, step148758⟩, True.intro⟩, True.intro⟩, step148759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86999 : Forces 13 101 10 [1,6,0,4,0,0,0,0,8,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0xca689e31482c418820c2),(1053,p 0x9a279a314824418820c2),(2632,p 0x2279a294a)] ?_
  decide +kernel

theorem step42071 : Forces 13 101 9 [1,6,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86994⟩, True.intro⟩, step86995⟩, step86996⟩, step86997⟩, step86998⟩, True.intro⟩, step86999⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

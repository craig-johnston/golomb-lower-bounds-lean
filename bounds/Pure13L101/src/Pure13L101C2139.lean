import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step99316 : Forces 13 101 10 [2,4,0,0,0,1,0,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165348 : Forces 13 101 11 [2,4,9,0,0,1,0,0,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step252612 : Forces 13 101 12 [2,4,9,10,0,1,0,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step252613 : Forces 13 101 12 [2,4,9,10,11,1,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step252614 : Forces 13 101 12 [2,4,9,10,0,1,11,0,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x19294926420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step348666 : Forces 13 101 13 [2,4,9,10,0,1,0,11,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348667 : Forces 13 101 13 [2,4,9,10,12,1,0,11,7,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348668 : Forces 13 101 13 [2,4,9,10,0,1,12,11,7,0,5,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step348669 : Forces 13 101 13 [2,4,9,10,0,1,0,11,7,12,5,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step252615 : Forces 13 101 12 [2,4,9,10,0,1,0,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step348666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348667⟩, True.intro⟩, step348668⟩, True.intro⟩, True.intro⟩, step348669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252616 : Forces 13 101 12 [2,4,9,10,0,1,0,0,7,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step165349 : Forces 13 101 11 [2,4,9,10,0,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step252612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252613⟩, True.intro⟩, step252614⟩, step252615⟩, True.intro⟩, step252616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165350 : Forces 13 101 11 [2,4,9,0,10,1,0,0,7,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x19314932992730839468c41862083102),(1,p 0xc94a4933c73982108),(1,p 0x14a5133c73982108),(2,p 0x14a5113c73982108)] ?_
  decide +kernel

theorem step165351 : Forces 13 101 11 [2,4,9,0,0,1,10,0,7,0,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step252617 : Forces 13 101 12 [2,4,9,0,0,1,0,10,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step348670 : Forces 13 101 13 [2,4,9,11,0,1,0,10,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348671 : Forces 13 101 13 [2,4,9,11,12,1,0,10,7,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348672 : Forces 13 101 13 [2,4,9,11,0,1,12,10,7,0,5,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step348673 : Forces 13 101 13 [2,4,9,11,0,1,0,10,7,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step252618 : Forces 13 101 12 [2,4,9,11,0,1,0,10,7,0,5,3] [] Required := by
  refine splitGap ?_ step348670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348671⟩, True.intro⟩, step348672⟩, True.intro⟩, True.intro⟩, step348673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252619 : Forces 13 101 12 [2,4,9,0,11,1,0,10,7,0,5,3] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730839468c41862083102),(3,p 0x5a943c73982108),(1,p 0x52943c73982108)] ?_
  decide +kernel

theorem step252620 : Forces 13 101 12 [2,4,9,0,0,1,11,10,7,0,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e68841842082102),(1428,p 0x294a1a2108)] ?_
  decide +kernel

theorem step252621 : Forces 13 101 12 [2,4,9,0,0,1,0,10,7,11,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x1320e61e68841842082102),(714,p 0xf1ce61a2108),(714,p 0x1a2108)] ?_
  decide +kernel

theorem step165352 : Forces 13 101 11 [2,4,9,0,0,1,0,10,7,0,5,3] [] Required := by
  refine splitGap ?_ step252617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252618⟩, step252619⟩, True.intro⟩, step252620⟩, True.intro⟩, True.intro⟩, step252621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165353 : Forces 13 101 11 [2,4,9,0,0,1,0,0,7,10,5,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step99317 : Forces 13 101 10 [2,4,9,0,0,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step165348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165349⟩, step165350⟩, True.intro⟩, step165351⟩, step165352⟩, True.intro⟩, step165353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165354 : Forces 13 101 11 [2,4,0,9,0,1,0,0,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252622 : Forces 13 101 12 [2,4,10,9,0,1,0,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step252623 : Forces 13 101 12 [2,4,10,9,11,1,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step252624 : Forces 13 101 12 [2,4,10,9,0,1,11,0,7,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step348674 : Forces 13 101 13 [2,4,10,9,0,1,0,11,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348675 : Forces 13 101 13 [2,4,10,9,12,1,0,11,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step348676 : Forces 13 101 13 [2,4,10,9,0,1,12,11,7,0,5,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step348677 : Forces 13 101 13 [2,4,10,9,0,1,0,11,7,12,5,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step252625 : Forces 13 101 12 [2,4,10,9,0,1,0,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step348674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348675⟩, True.intro⟩, step348676⟩, True.intro⟩, True.intro⟩, step348677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252626 : Forces 13 101 12 [2,4,10,9,0,1,0,0,7,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step165355 : Forces 13 101 11 [2,4,10,9,0,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step252622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252623⟩, True.intro⟩, step252624⟩, step252625⟩, True.intro⟩, step252626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348678 : Forces 13 101 13 [2,4,0,9,10,1,0,0,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step348679 : Forces 13 101 13 [2,4,12,9,10,1,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step431954 : Forces 13 101 15 [2,4,0,9,10,1,12,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431955 : Forces 13 101 15 [2,4,14,9,10,1,12,0,7,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step431956 : Forces 13 101 15 [2,4,0,9,10,1,12,14,7,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x64c52462903c618830c2)] ?_
  decide +kernel

theorem step431957 : Forces 13 101 15 [2,4,0,9,10,1,12,0,7,14,5,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step403678 : Forces 13 101 14 [2,4,0,9,10,1,12,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431956⟩, True.intro⟩, step431957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348680 : Forces 13 101 13 [2,4,0,9,10,1,12,0,7,0,5,3] [] Required := by
  refine advance 5 7 ?_ step403678
  decide +kernel

theorem step348681 : Forces 13 101 13 [2,4,0,9,10,1,0,12,7,0,5,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step348682 : Forces 13 101 13 [2,4,0,9,10,1,0,0,7,12,5,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step252627 : Forces 13 101 12 [2,4,0,9,10,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step348678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348680⟩, step348681⟩, True.intro⟩, step348682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165356 : Forces 13 101 11 [2,4,0,9,10,1,0,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step252627
  decide +kernel

theorem step165357 : Forces 13 101 11 [2,4,0,9,0,1,10,0,7,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252628 : Forces 13 101 12 [2,4,0,9,0,1,0,10,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252629 : Forces 13 101 12 [2,4,11,9,0,1,0,10,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step252630 : Forces 13 101 12 [2,4,0,9,11,1,0,10,7,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252631 : Forces 13 101 12 [2,4,0,9,0,1,11,10,7,0,5,3] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step252632 : Forces 13 101 12 [2,4,0,9,0,1,0,10,7,11,5,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step165358 : Forces 13 101 11 [2,4,0,9,0,1,0,10,7,0,5,3] [] Required := by
  refine splitGap ?_ step252628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252629⟩, True.intro⟩, step252630⟩, True.intro⟩, step252631⟩, True.intro⟩, True.intro⟩, step252632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165359 : Forces 13 101 11 [2,4,0,9,0,1,0,0,7,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2)] ?_
  decide +kernel

theorem step99318 : Forces 13 101 10 [2,4,0,9,0,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step165354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165355⟩, True.intro⟩, step165356⟩, True.intro⟩, step165357⟩, step165358⟩, True.intro⟩, step165359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252633 : Forces 13 101 12 [2,4,0,0,9,1,0,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step348683 : Forces 13 101 13 [2,4,11,0,9,1,0,0,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348684 : Forces 13 101 13 [2,4,11,12,9,1,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step348685 : Forces 13 101 13 [2,4,11,0,9,1,12,0,7,0,5,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step403679 : Forces 13 101 14 [2,4,11,0,9,1,0,12,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403680 : Forces 13 101 14 [2,4,11,13,9,1,0,12,7,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403681 : Forces 13 101 14 [2,4,11,0,9,1,13,12,7,0,5,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step403682 : Forces 13 101 14 [2,4,11,0,9,1,0,12,7,13,5,3] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step348686 : Forces 13 101 13 [2,4,11,0,9,1,0,12,7,0,5,3] [] Required := by
  refine splitGap ?_ step403679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403680⟩, True.intro⟩, True.intro⟩, step403681⟩, True.intro⟩, True.intro⟩, step403682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348687 : Forces 13 101 13 [2,4,11,0,9,1,0,0,7,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252634 : Forces 13 101 12 [2,4,11,0,9,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step348683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348684⟩, True.intro⟩, True.intro⟩, step348685⟩, step348686⟩, True.intro⟩, step348687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348688 : Forces 13 101 13 [2,4,0,11,9,1,0,0,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step348689 : Forces 13 101 13 [2,4,12,11,9,1,0,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step431958 : Forces 13 101 15 [2,4,0,11,9,1,12,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431959 : Forces 13 101 15 [2,4,14,11,9,1,12,0,7,0,5,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step431960 : Forces 13 101 15 [2,4,0,11,9,1,12,14,7,0,5,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step431961 : Forces 13 101 15 [2,4,0,11,9,1,12,0,7,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403683 : Forces 13 101 14 [2,4,0,11,9,1,12,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431960⟩, True.intro⟩, step431961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348690 : Forces 13 101 13 [2,4,0,11,9,1,12,0,7,0,5,3] [] Required := by
  refine advance 5 7 ?_ step403683
  decide +kernel

theorem step348691 : Forces 13 101 13 [2,4,0,11,9,1,0,12,7,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step348692 : Forces 13 101 13 [2,4,0,11,9,1,0,0,7,12,5,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step252635 : Forces 13 101 12 [2,4,0,11,9,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step348688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348690⟩, step348691⟩, True.intro⟩, step348692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403684 : Forces 13 101 14 [2,4,0,0,9,1,11,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431962 : Forces 13 101 15 [2,4,13,0,9,1,11,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444465 : Forces 13 101 16 [2,4,13,14,9,1,11,0,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444466 : Forces 13 101 16 [2,4,13,14,9,1,11,15,7,0,5,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step444467 : Forces 13 101 16 [2,4,13,14,9,1,11,0,7,15,5,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step431963 : Forces 13 101 15 [2,4,13,14,9,1,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step444465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444466⟩, True.intro⟩, step444467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431964 : Forces 13 101 15 [2,4,13,0,9,1,11,14,7,0,5,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step431965 : Forces 13 101 15 [2,4,13,0,9,1,11,0,7,14,5,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step403685 : Forces 13 101 14 [2,4,13,0,9,1,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431964⟩, True.intro⟩, step431965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431966 : Forces 13 101 15 [2,4,0,13,9,1,11,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step444468 : Forces 13 101 16 [2,4,14,13,9,1,11,0,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444469 : Forces 13 101 16 [2,4,14,13,9,1,11,15,7,0,5,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step444470 : Forces 13 101 16 [2,4,14,13,9,1,11,0,7,15,5,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step431967 : Forces 13 101 15 [2,4,14,13,9,1,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step444468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444469⟩, True.intro⟩, step444470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431968 : Forces 13 101 15 [2,4,0,13,9,1,11,14,7,0,5,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step431969 : Forces 13 101 15 [2,4,0,13,9,1,11,0,7,14,5,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step403686 : Forces 13 101 14 [2,4,0,13,9,1,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431968⟩, True.intro⟩, step431969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431970 : Forces 13 101 15 [2,4,0,0,9,1,11,13,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431971 : Forces 13 101 15 [2,4,14,0,9,1,11,13,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step431972 : Forces 13 101 15 [2,4,0,14,9,1,11,13,7,0,5,3] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step431973 : Forces 13 101 15 [2,4,0,0,9,1,11,13,7,14,5,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step403687 : Forces 13 101 14 [2,4,0,0,9,1,11,13,7,0,5,3] [] Required := by
  refine splitGap ?_ step431970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431971⟩, step431972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403688 : Forces 13 101 14 [2,4,0,0,9,1,11,0,7,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348693 : Forces 13 101 13 [2,4,0,0,9,1,11,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step403684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403685⟩, step403686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403687⟩, True.intro⟩, step403688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252636 : Forces 13 101 12 [2,4,0,0,9,1,11,0,7,0,5,3] [] Required := by
  refine advance 5 7 ?_ step348693
  decide +kernel

theorem step348694 : Forces 13 101 13 [2,4,0,0,9,1,0,11,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348695 : Forces 13 101 13 [2,4,12,0,9,1,0,11,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step403689 : Forces 13 101 14 [2,4,0,12,9,1,0,11,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step403690 : Forces 13 101 14 [2,4,13,12,9,1,0,11,7,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403691 : Forces 13 101 14 [2,4,0,12,9,1,13,11,7,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step403692 : Forces 13 101 14 [2,4,0,12,9,1,0,11,7,13,5,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step348696 : Forces 13 101 13 [2,4,0,12,9,1,0,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step403689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403691⟩, True.intro⟩, True.intro⟩, step403692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431974 : Forces 13 101 15 [2,4,0,0,9,1,12,11,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431975 : Forces 13 101 15 [2,4,14,0,9,1,12,11,7,0,5,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step431976 : Forces 13 101 15 [2,4,0,14,9,1,12,11,7,0,5,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step431977 : Forces 13 101 15 [2,4,0,0,9,1,12,11,7,14,5,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step403693 : Forces 13 101 14 [2,4,0,0,9,1,12,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step431974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431975⟩, step431976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348697 : Forces 13 101 13 [2,4,0,0,9,1,12,11,7,0,5,3] [] Required := by
  refine advance 5 7 ?_ step403693
  decide +kernel

theorem step403694 : Forces 13 101 14 [2,4,0,0,9,1,0,11,7,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403695 : Forces 13 101 14 [2,4,13,0,9,1,0,11,7,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step431978 : Forces 13 101 15 [2,4,0,13,9,1,0,11,7,12,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431979 : Forces 13 101 15 [2,4,14,13,9,1,0,11,7,12,5,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step431980 : Forces 13 101 15 [2,4,0,13,9,1,14,11,7,12,5,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step403696 : Forces 13 101 14 [2,4,0,13,9,1,0,11,7,12,5,3] [] Required := by
  refine splitGap ?_ step431978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403697 : Forces 13 101 14 [2,4,0,0,9,1,13,11,7,12,5,3] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step348698 : Forces 13 101 13 [2,4,0,0,9,1,0,11,7,12,5,3] [] Required := by
  refine splitGap ?_ step403694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403695⟩, step403696⟩, True.intro⟩, True.intro⟩, step403697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252637 : Forces 13 101 12 [2,4,0,0,9,1,0,11,7,0,5,3] [] Required := by
  refine splitGap ?_ step348694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348695⟩, step348696⟩, True.intro⟩, True.intro⟩, step348697⟩, True.intro⟩, True.intro⟩, step348698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252638 : Forces 13 101 12 [2,4,0,0,9,1,0,0,7,11,5,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step165360 : Forces 13 101 11 [2,4,0,0,9,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step252633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252634⟩, step252635⟩, True.intro⟩, True.intro⟩, step252636⟩, step252637⟩, True.intro⟩, step252638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99319 : Forces 13 101 10 [2,4,0,0,9,1,0,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step165360
  decide +kernel

theorem step252639 : Forces 13 101 12 [2,4,0,0,0,1,9,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step252640 : Forces 13 101 12 [2,4,11,0,0,1,9,0,7,0,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step252641 : Forces 13 101 12 [2,4,0,11,0,1,9,0,7,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step403698 : Forces 13 101 14 [2,4,0,0,11,1,9,0,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431981 : Forces 13 101 15 [2,4,13,0,11,1,9,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444471 : Forces 13 101 16 [2,4,13,14,11,1,9,0,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444472 : Forces 13 101 16 [2,4,13,14,11,1,9,15,7,0,5,3] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step444473 : Forces 13 101 16 [2,4,13,14,11,1,9,0,7,15,5,3] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step431982 : Forces 13 101 15 [2,4,13,14,11,1,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step444471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444472⟩, True.intro⟩, step444473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431983 : Forces 13 101 15 [2,4,13,0,11,1,9,14,7,0,5,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step431984 : Forces 13 101 15 [2,4,13,0,11,1,9,0,7,14,5,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step403699 : Forces 13 101 14 [2,4,13,0,11,1,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431983⟩, True.intro⟩, step431984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431985 : Forces 13 101 15 [2,4,0,13,11,1,9,0,7,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step444474 : Forces 13 101 16 [2,4,14,13,11,1,9,0,7,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444475 : Forces 13 101 16 [2,4,14,13,11,1,9,15,7,0,5,3] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step444476 : Forces 13 101 16 [2,4,14,13,11,1,9,0,7,15,5,3] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step431986 : Forces 13 101 15 [2,4,14,13,11,1,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step444474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444475⟩, True.intro⟩, step444476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431987 : Forces 13 101 15 [2,4,0,13,11,1,9,14,7,0,5,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step431988 : Forces 13 101 15 [2,4,0,13,11,1,9,0,7,14,5,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step403700 : Forces 13 101 14 [2,4,0,13,11,1,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step431985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431987⟩, True.intro⟩, step431988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403701 : Forces 13 101 14 [2,4,0,0,11,1,9,13,7,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x19314914a40f24418820c2)] ?_
  decide +kernel

theorem step403702 : Forces 13 101 14 [2,4,0,0,11,1,9,0,7,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step348699 : Forces 13 101 13 [2,4,0,0,11,1,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step403698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403699⟩, step403700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403701⟩, True.intro⟩, step403702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252642 : Forces 13 101 12 [2,4,0,0,11,1,9,0,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step348699
  decide +kernel

theorem step252643 : Forces 13 101 12 [2,4,0,0,0,1,9,11,7,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step252644 : Forces 13 101 12 [2,4,0,0,0,1,9,0,7,11,5,3] [] Required := by
  refine priced 25 [(1,p 0x54941c4a0c3cd24418820c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(2,p 0x4c841c420c3cd24318818c2)] ?_
  decide +kernel

theorem step165361 : Forces 13 101 11 [2,4,0,0,0,1,9,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step252639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252640⟩, step252641⟩, step252642⟩, True.intro⟩, True.intro⟩, step252643⟩, True.intro⟩, step252644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99320 : Forces 13 101 10 [2,4,0,0,0,1,9,0,7,0,5,3] [] Required := by
  refine advance 5 7 ?_ step165361
  decide +kernel

theorem step165362 : Forces 13 101 11 [2,4,0,0,0,1,0,9,7,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165363 : Forces 13 101 11 [2,4,10,0,0,1,0,9,7,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step252645 : Forces 13 101 12 [2,4,0,10,0,1,0,9,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348700 : Forces 13 101 13 [2,4,11,10,0,1,0,9,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348701 : Forces 13 101 13 [2,4,11,10,12,1,0,9,7,0,5,3] [] Required := by
  refine priced 10003 [(488,p 0x64c52462904c939841ca),(732,p 0x64c52452904c939839ca),(487,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step348702 : Forces 13 101 13 [2,4,11,10,0,1,12,9,7,0,5,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step348703 : Forces 13 101 13 [2,4,11,10,0,1,0,9,7,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252646 : Forces 13 101 12 [2,4,11,10,0,1,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step348700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348701⟩, True.intro⟩, step348702⟩, True.intro⟩, True.intro⟩, step348703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403703 : Forces 13 101 14 [2,4,0,10,11,1,0,9,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step403704 : Forces 13 101 14 [2,4,13,10,11,1,0,9,7,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403705 : Forces 13 101 14 [2,4,0,10,11,1,13,9,7,0,5,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step403706 : Forces 13 101 14 [2,4,0,10,11,1,0,9,7,13,5,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step348704 : Forces 13 101 13 [2,4,0,10,11,1,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step403703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403705⟩, True.intro⟩, True.intro⟩, step403706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252647 : Forces 13 101 12 [2,4,0,10,11,1,0,9,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step348704
  decide +kernel

theorem step252648 : Forces 13 101 12 [2,4,0,10,0,1,11,9,7,0,5,3] [] Required := by
  refine priced 9997 [(185,p 0xc98a48c520528e294626414834618830c2),(741,p 0x326292294822314824418820c2),(555,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step252649 : Forces 13 101 12 [2,4,0,10,0,1,0,9,7,11,5,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step165364 : Forces 13 101 11 [2,4,0,10,0,1,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step252645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252646⟩, True.intro⟩, step252647⟩, True.intro⟩, step252648⟩, True.intro⟩, True.intro⟩, step252649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348705 : Forces 13 101 13 [2,4,0,0,10,1,0,9,7,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348706 : Forces 13 101 13 [2,4,12,0,10,1,0,9,7,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step403707 : Forces 13 101 14 [2,4,0,12,10,1,0,9,7,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step403708 : Forces 13 101 14 [2,4,13,12,10,1,0,9,7,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403709 : Forces 13 101 14 [2,4,0,12,10,1,13,9,7,0,5,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step431989 : Forces 13 101 15 [2,4,0,12,10,1,0,9,7,13,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431990 : Forces 13 101 15 [2,4,14,12,10,1,0,9,7,13,5,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step431991 : Forces 13 101 15 [2,4,0,12,10,1,14,9,7,13,5,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step403710 : Forces 13 101 14 [2,4,0,12,10,1,0,9,7,13,5,3] [] Required := by
  refine splitGap ?_ step431989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348707 : Forces 13 101 13 [2,4,0,12,10,1,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step403707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403709⟩, True.intro⟩, True.intro⟩, step403710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348708 : Forces 13 101 13 [2,4,0,0,10,1,12,9,7,0,5,3] [] Required := by
  refine priced 9998 [(312,p 0x64c5246290294714a31134618830c2),(938,p 0x19314914a40d24418820c2),(625,p 0x18c6)] ?_
  decide +kernel

theorem step403711 : Forces 13 101 14 [2,4,0,0,10,1,0,9,7,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403712 : Forces 13 101 14 [2,4,13,0,10,1,0,9,7,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step403713 : Forces 13 101 14 [2,4,0,13,10,1,0,9,7,12,5,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step403714 : Forces 13 101 14 [2,4,0,0,10,1,13,9,7,12,5,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step348709 : Forces 13 101 13 [2,4,0,0,10,1,0,9,7,12,5,3] [] Required := by
  refine splitGap ?_ step403711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403712⟩, step403713⟩, True.intro⟩, True.intro⟩, step403714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252650 : Forces 13 101 12 [2,4,0,0,10,1,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step348705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348706⟩, step348707⟩, True.intro⟩, True.intro⟩, step348708⟩, True.intro⟩, True.intro⟩, step348709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165365 : Forces 13 101 11 [2,4,0,0,10,1,0,9,7,0,5,3] [] Required := by
  refine advance 4 6 ?_ step252650
  decide +kernel

theorem step165366 : Forces 13 101 11 [2,4,0,0,0,1,10,9,7,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step165367 : Forces 13 101 11 [2,4,0,0,0,1,0,9,7,10,5,3] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99321 : Forces 13 101 10 [2,4,0,0,0,1,0,9,7,0,5,3] [] Required := by
  refine splitGap ?_ step165362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165363⟩, step165364⟩, step165365⟩, True.intro⟩, step165366⟩, True.intro⟩, True.intro⟩, step165367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99322 : Forces 13 101 10 [2,4,0,0,0,1,0,0,7,9,5,3] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48692 : Forces 13 101 9 [2,4,0,0,0,1,0,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step99316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99317⟩, step99318⟩, step99319⟩, True.intro⟩, step99320⟩, step99321⟩, True.intro⟩, step99322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21359 : Forces 13 101 8 [2,4,0,0,0,1,0,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48692
  decide +kernel

theorem step21360 : Forces 13 101 8 [2,4,0,0,0,1,0,0,0,7,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x32aa241cc3cd24418820c2),(1428,p 0x4d13c739869218c6),(1429,p 0x4210)] ?_
  decide +kernel

end Pure13L101

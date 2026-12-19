import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9669 : Forces 14 118 9 [1,4,7,0,0,6,0,3,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e62278c41852082902),(2,p 0x36db6a94941320e61e68841842082102),(2,p 0x36daa99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9670 : Forces 14 118 9 [1,4,7,8,0,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(71,p 0x1b6db6cd4a0c94731320a40c51862883142),(71,p 0x1b6db6cd4a0a92731320a40c51862883142),(71,p 0x1b6db6cd4a0a92731320a40c51852882942),(23,p 0x1b6db6cd4a0a92731118a40a51852882942),(472,p 0x1b6db5cb4a0992731118a40a51852882942),(366,p 0x36db6a94941320e61e3148),(118,p 0x36db2a94941320e61a2948),(154,p 0xdb6aa64a50447398314a),(1334,p 0x6318)] ?_
  decide +kernel

theorem step9671 : Forces 14 118 9 [1,4,7,0,8,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 9998 [(571,p 0x1b6db6cd4a0a92730939488c41862083102),(143,p 0x1b6db5cb4a0992730839468c41862083102),(286,p 0xdb6aa64a504483982108),(286,p 0x1b5d525292239cc),(857,p 0xdae5294)] ?_
  decide +kernel

theorem step9672 : Forces 14 118 9 [1,4,7,0,0,6,8,3,0,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step9673 : Forces 14 118 9 [1,4,7,0,0,6,0,3,8,0,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step18761 : Forces 14 118 10 [1,4,7,0,0,6,0,3,0,8,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18762 : Forces 14 118 10 [1,4,7,9,0,6,0,3,0,8,0,0,2] [] Required := by
  refine priced 10000 [(71,p 0xdb66ad46cd4a0c94731320a40c51862883142),(71,p 0xdb66ad46cd4a0a92731320a40c51862883142),(71,p 0xdb66ad46cd4a0a92731320a40c51852882942),(23,p 0xdb66ad46cd4a0a92731118a40a51852882942),(472,p 0xdb66ad45cb4a0992731118a40a51852882942),(366,p 0x1b6cd5a8a94941320e61e3148),(118,p 0x1b6cc5a8a94941320e61a2948),(154,p 0x1b356b264a50447398314a),(1334,p 0x6318)] ?_
  decide +kernel

theorem step18763 : Forces 14 118 10 [1,4,7,0,9,6,0,3,0,8,0,0,2] [] Required := by
  refine priced 10001 [(638,p 0xdb66ad464b4a0a92730839468c41852082902),(213,p 0xdb66ad45ca4a0992730839468c41852082902),(213,p 0xdb66ad454a4a0990730839468a41842082102),(1064,p 0xd96b5894a439ce),(425,p 0x365ad6)] ?_
  decide +kernel

theorem step18764 : Forces 14 118 10 [1,4,7,0,0,6,9,3,0,8,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step18765 : Forces 14 118 10 [1,4,7,0,0,6,0,3,9,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step18766 : Forces 14 118 10 [1,4,7,0,0,6,0,3,0,8,9,0,2] [] Required := by
  refine priced 10000 [(169,p 0xd9ac58d628d9a941524e62268c41862083102),(122,p 0xd9ac58d628b96941524e62268c41852082902),(353,p 0xd9ac58d628b96941320e62268c41852082902),(123,p 0xd9ac58d628b96941320e62268a41842082102),(337,p 0xd9ac58d628a94941120e61a58841842082102),(675,p 0x6cd62ca92941120e61a2108)] ?_
  decide +kernel

theorem step18767 : Forces 14 118 10 [1,4,7,0,0,6,0,3,0,8,0,9,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step9674 : Forces 14 118 9 [1,4,7,0,0,6,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step18761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18762⟩, step18763⟩, True.intro⟩, step18764⟩, True.intro⟩, step18765⟩, True.intro⟩, step18766⟩, step18767⟩, True.intro⟩
  decide +kernel

theorem step9675 : Forces 14 118 9 [1,4,7,0,0,6,0,3,0,0,8,0,2] [] Required := by
  refine priced 10000 [(161,p 0x1b358b36d9a941728e62668c41862083102),(135,p 0x1b358b36d98941524e62268c41862083102),(282,p 0x1b358b36b96941324e62268c41852082902),(161,p 0x1b358b36b96941320e62268a41842082102),(81,p 0x1b358b2ea94941120e61a58841842082102),(1048,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step18768 : Forces 14 118 10 [1,4,7,0,0,6,0,3,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step18769 : Forces 14 118 10 [1,4,7,9,0,6,0,3,0,0,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x1b5d529282241cc3462902946),(1,p 0x36aa64a50447398314a),(1,p 0xbaa992940739c294a)] ?_
  decide +kernel

theorem step18770 : Forces 14 118 10 [1,4,7,0,9,6,0,3,0,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x6db5cb4a0a92730839468c41862083102),(2500,p 0x175494a439ce)] ?_
  decide +kernel

theorem step18771 : Forces 14 118 10 [1,4,7,0,0,6,9,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step18772 : Forces 14 118 10 [1,4,7,0,0,6,0,3,9,0,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step150798 : Forces 14 118 14 [1,4,7,0,0,6,0,3,0,9,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step150799 : Forces 14 118 14 [1,4,7,13,0,6,0,3,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cc5a8a94941320e61a2948),(1,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step168409 : Forces 14 118 15 [1,4,7,0,13,6,0,3,0,9,0,8,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168410 : Forces 14 118 15 [1,4,7,14,13,6,0,3,0,9,0,8,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51529282241cc)] ?_
  decide +kernel

theorem step168411 : Forces 14 118 15 [1,4,7,0,13,6,14,3,0,9,0,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step168412 : Forces 14 118 15 [1,4,7,0,13,6,0,3,14,9,0,8,2] [] Required := by
  refine priced 28 [(2,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xd96b51120e6122106)] ?_
  decide +kernel

theorem step168413 : Forces 14 118 15 [1,4,7,0,13,6,0,3,0,9,14,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step150800 : Forces 14 118 14 [1,4,7,0,13,6,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step168409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168410⟩, True.intro⟩, True.intro⟩, step168411⟩, True.intro⟩, step168412⟩, True.intro⟩, step168413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150801 : Forces 14 118 14 [1,4,7,0,0,6,13,3,0,9,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x1b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step150802 : Forces 14 118 14 [1,4,7,0,0,6,0,3,13,9,0,8,2] [] Required := by
  refine priced 10000 [(625,p 0x366ad435691ab41528e62678c41862083102),(312,p 0xd96b51120e61a48841842082102),(313,p 0x365ad44483986922106)] ?_
  decide +kernel

theorem step150803 : Forces 14 118 14 [1,4,7,0,0,6,0,3,0,9,13,8,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e61e58841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step113880 : Forces 14 118 13 [1,4,7,0,0,6,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step150798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150799⟩, step150800⟩, True.intro⟩, step150801⟩, True.intro⟩, step150802⟩, True.intro⟩, step150803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67369 : Forces 14 118 12 [1,4,7,0,0,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step113880
  decide +kernel

theorem step35441 : Forces 14 118 11 [1,4,7,0,0,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step67369
  decide +kernel

theorem step18773 : Forces 14 118 10 [1,4,7,0,0,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 11 13 ?_ step35441
  decide +kernel

theorem step18774 : Forces 14 118 10 [1,4,7,0,0,6,0,3,0,0,9,8,2] [] Required := by
  refine priced 16 [(1,p 0x36b94941120e61e68a41842082102),(1,p 0x2ea92941120e61a48841842082102),(1,p 0xba64a504473986922106),(1,p 0x2e992940f1ce61a2108),(2,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step9676 : Forces 14 118 9 [1,4,7,0,0,6,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step18768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18769⟩, step18770⟩, True.intro⟩, step18771⟩, True.intro⟩, step18772⟩, step18773⟩, step18774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4083 : Forces 14 118 8 [1,4,7,0,0,6,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9670⟩, step9671⟩, True.intro⟩, step9672⟩, True.intro⟩, step9673⟩, step9674⟩, step9675⟩, step9676⟩, True.intro⟩
  decide +kernel

theorem step4084 : Forces 14 118 8 [1,4,0,7,0,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(397,p 0x36db6d9a941528e626414834618830c2),(555,p 0x36db6a94941320e61e314824418820c2),(80,p 0x36db2a94941320e61a314824418820c2),(158,p 0x36daea92941320e61a314824418820c2),(80,p 0x36daea92941120e61a314824418820c2),(555,p 0x325ad6)] ?_
  decide +kernel

theorem step9677 : Forces 14 118 9 [1,4,0,0,7,6,0,3,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e610728f34518828c2),(2,p 0x36db6a94941320e60e728d24418820c2),(2,p 0x1b6d54c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9678 : Forces 14 118 9 [1,4,8,0,7,6,0,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step9679 : Forces 14 118 9 [1,4,0,8,7,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 84 [(2,p 0x1b6db6cb4a0a92730939441c834618830c2),(4,p 0x1b6db6cb4a0a92730839439c834518828c2),(2,p 0x1b6db5cb4a0992730839439c834518828c2),(1,p 0x1b5ca52841ce)] ?_
  decide +kernel

theorem step9680 : Forces 14 118 9 [1,4,0,0,7,6,8,3,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0xdb6db65a50292712930f34518828c2),(2,p 0x6db6d5292812938d24418820c2),(2,p 0x36daa99294091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9681 : Forces 14 118 9 [1,4,0,0,7,6,0,3,8,0,0,0,2] [] Required := by
  refine priced 9999 [(190,p 0x1b6db35491aa4172ce614729334618830c2),(131,p 0x1b6db35491aa41524e612729134618830c2),(277,p 0x1b6db35491aa41524e612728d34618830c2),(131,p 0x1b6db2d4916a41324e612728d34618830c2),(416,p 0x1b6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step9682 : Forces 14 118 9 [1,4,0,0,7,6,0,3,0,8,0,0,2] [] Required := by
  refine priced 10003 [(330,p 0x1b6cd5a8d9a941728e612729134618830c2),(439,p 0x1b6cd5a8b96941320e610728d2c418820c2),(330,p 0x1b6cd5a8a94941320e610728d2c418820c2),(220,p 0x365ad61c318818c2)] ?_
  decide +kernel

theorem step9683 : Forces 14 118 9 [1,4,0,0,7,6,0,3,0,0,8,0,2] [] Required := by
  refine priced 9999 [(66,p 0x1b358b36d9a941728e612729134618830c2),(460,p 0x1b358b36d9a941524e612729134618830c2),(132,p 0x1b358b36b94941120e610728d2c418820c2),(789,p 0xd9ac5974c94a088e730b1c318818c2),(132,p 0xd9ac5974c94a088e73091c318818c2),(263,p 0xc6305294)] ?_
  decide +kernel

theorem step18775 : Forces 14 118 10 [1,4,0,0,7,6,0,3,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step18776 : Forces 14 118 10 [1,4,9,0,7,6,0,3,0,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step18777 : Forces 14 118 10 [1,4,0,9,7,6,0,3,0,0,0,8,2] [] Required := by
  refine priced 84 [(2,p 0x6db6cb4a0a92730939441c834618830c2),(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x6db5cb4a0992730839439c834518828c2),(1,p 0x5ca52841ce)] ?_
  decide +kernel

theorem step18778 : Forces 14 118 10 [1,4,0,0,7,6,9,3,0,0,0,8,2] [] Required := by
  refine priced 10003 [(222,p 0x6db6cb4a05a4e29261292913c718838c2),(445,p 0x36db65250292712930f2c518828c2),(555,p 0xdaea92940b1c318818c2),(334,p 0x36b94948b1c318818c2)] ?_
  decide +kernel

theorem step18779 : Forces 14 118 10 [1,4,0,0,7,6,0,3,9,0,0,8,2] [] Required := by
  refine priced 10002 [(157,p 0x6db35491aa41728e612729134618830c2),(392,p 0x6db35491aa41524e612729134618830c2),(157,p 0x6db35491aa41524e612728d34618830c2),(431,p 0x6ca52888e73091c318818c2),(79,p 0x2e52941c318818c2)] ?_
  decide +kernel

theorem step18780 : Forces 14 118 10 [1,4,0,0,7,6,0,3,0,9,0,8,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a8d9a941528e612729134618830c2),(3,p 0x6cd5a8b94941320e610728d2c418820c2),(1,p 0x365ad44c94a088e73091c318818c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step18781 : Forces 14 118 10 [1,4,0,0,7,6,0,3,0,0,9,8,2] [] Required := by
  refine priced 10006 [(556,p 0x36d9a941524e612729134618830c2),(1111,p 0x174c94a088e730b1c318818c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step9684 : Forces 14 118 9 [1,4,0,0,7,6,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step18775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18776⟩, step18777⟩, True.intro⟩, True.intro⟩, step18778⟩, True.intro⟩, step18779⟩, step18780⟩, step18781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4085 : Forces 14 118 8 [1,4,0,0,7,6,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9678⟩, step9679⟩, True.intro⟩, True.intro⟩, step9680⟩, True.intro⟩, step9681⟩, step9682⟩, step9683⟩, step9684⟩, True.intro⟩
  decide +kernel

theorem step4086 : Forces 14 118 8 [1,4,0,0,0,6,7,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(132,p 0x36db6d9a940d49c6a4c5d544818840c2),(66,p 0x36db6d9a940d49c5a4c55344818840c2),(891,p 0x1b6db54a4a04a4e3cd24418820c2),(363,p 0xdb6aa64a503491c318818c2),(281,p 0x6b18)] ?_
  decide +kernel

theorem step4087 : Forces 14 118 8 [1,4,0,0,0,6,0,3,7,0,0,0,2] [] Required := by
  refine priced 10003 [(513,p 0x36db66a9235482a51cc4cf34618830c2),(128,p 0x36db25a9229482649cc3cd24418820c2),(128,p 0x36dae5a9229482649cc3cd24418820c2),(128,p 0x36dae5a9229482649cc34d24418820c2),(129,p 0x36dae529229482649cc34d24418820c2),(256,p 0x6db294a1e39cc3491c318818c2),(513,p 0x325ad6)] ?_
  decide +kernel

theorem step9685 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,7,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18782 : Forces 14 118 10 [1,4,8,0,0,6,0,3,0,7,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18783 : Forces 14 118 10 [1,4,8,9,0,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(1,p 0x1b6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step18784 : Forces 14 118 10 [1,4,8,0,9,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 10000 [(417,p 0xdb66ad46cd4a0a94730939488c41862083102),(416,p 0xdb66ad45cb4a0a92730839468c41852082902),(834,p 0x6cb5ac39ce),(833,p 0x365ad6)] ?_
  decide +kernel

theorem step18785 : Forces 14 118 10 [1,4,8,0,0,6,9,3,0,7,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step18786 : Forces 14 118 10 [1,4,8,0,0,6,0,3,9,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step18787 : Forces 14 118 10 [1,4,8,0,0,6,0,3,0,7,9,0,2] [] Required := by
  refine priced 10000 [(169,p 0xd9ac58d628d9a941524e62268c41862083102),(122,p 0xd9ac58d628b96941524e62268c41852082902),(353,p 0xd9ac58d628b96941320e62268c41852082902),(123,p 0xd9ac58d628b96941320e62268a41842082102),(337,p 0xd9ac58d628a94941120e61a58841842082102),(675,p 0x6cd62ca92941120e61a2108)] ?_
  decide +kernel

theorem step35442 : Forces 14 118 11 [1,4,8,0,0,6,0,3,0,7,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step35443 : Forces 14 118 11 [1,4,8,10,0,6,0,3,0,7,0,9,2] [] Required := by
  refine priced 10002 [(392,p 0x366ad46cb4a0a9473111ca40c51862883142),(196,p 0x6cd5a8b94941320e61e3148),(588,p 0x6cd5a8a94941320e61e3148),(197,p 0x6cd5a8a94941120e61e3148)] ?_
  decide +kernel

theorem step35444 : Forces 14 118 11 [1,4,8,0,10,6,0,3,0,7,0,9,2] [] Required := by
  refine priced 9997 [(571,p 0x366ad46cd4a0a94730939488c41862083102),(286,p 0x366ad454a4a0990730839468a41842082102),(572,p 0xb5ac39ce),(857,p 0x5ad6)] ?_
  decide +kernel

theorem step35445 : Forces 14 118 11 [1,4,8,0,0,6,10,3,0,7,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35446 : Forces 14 118 11 [1,4,8,0,0,6,0,3,10,7,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step35447 : Forces 14 118 11 [1,4,8,0,0,6,0,3,0,7,10,9,2] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108),(2353,p 0x294a)] ?_
  decide +kernel

theorem step18788 : Forces 14 118 10 [1,4,8,0,0,6,0,3,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step35442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35443⟩, step35444⟩, True.intro⟩, step35445⟩, True.intro⟩, step35446⟩, True.intro⟩, step35447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9686 : Forces 14 118 9 [1,4,8,0,0,6,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step18782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18783⟩, step18784⟩, True.intro⟩, step18785⟩, True.intro⟩, step18786⟩, True.intro⟩, step18787⟩, step18788⟩, True.intro⟩
  decide +kernel

theorem step9687 : Forces 14 118 9 [1,4,0,8,0,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96941524e622394834518828c2),(1,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9688 : Forces 14 118 9 [1,4,0,0,8,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 10003 [(330,p 0x1b6cd5a8d9a941728e612729134618830c2),(439,p 0x1b6cd5a8b96941320e610728d2c418820c2),(330,p 0x1b6cd5a8a94941320e610728d2c418820c2),(220,p 0x365ad61c318818c2)] ?_
  decide +kernel

theorem step9689 : Forces 14 118 9 [1,4,0,0,0,6,8,3,0,7,0,0,2] [] Required := by
  refine priced 5003 [(52,p 0x1b6cd5a8d9a940d49c6a4c6d544818840c2),(12,p 0x1b6cd5a8d9a940d49c5a4c55344818840c2),(22,p 0x1b6cd5a8d9a940d49c5a4c55134518828c2),(12,p 0x1b6cd5a8d9a940b49c5a4c55134518828c2),(507,p 0xdb66ad454a4a04a4e3cd24418820c2),(156,p 0x6cb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step9690 : Forces 14 118 9 [1,4,0,0,0,6,0,3,8,7,0,0,2] [] Required := by
  refine priced 10004 [(671,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(30,p 0x1b6cd5a86ad235682a49cc34d2c418820c2),(153,p 0xdb662d42d692a49cc34b24418820c2),(823,p 0xd63018c6)] ?_
  decide +kernel

theorem step9691 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,7,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac5172d282641cc44d2c418820c2)] ?_
  decide +kernel

theorem step18789 : Forces 14 118 10 [1,4,0,0,0,6,0,3,0,7,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step67370 : Forces 14 118 12 [1,4,9,0,0,6,0,3,0,7,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67371 : Forces 14 118 12 [1,4,9,11,0,6,0,3,0,7,0,8,2] [] Required := by
  refine priced 10000 [(345,p 0x366ad46cc4a0a94731120a40c51862883142),(172,p 0xd9ab51529282641cc3c62902946),(690,p 0x6cd5a8a94941320e61e3148),(172,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step113881 : Forces 14 118 13 [1,4,9,0,11,6,0,3,0,7,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113882 : Forces 14 118 13 [1,4,9,12,11,6,0,3,0,7,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113883 : Forces 14 118 13 [1,4,9,0,11,6,12,3,0,7,0,8,2] [] Required := by
  refine priced 10000 [(1579,p 0x6cd5a8a94940949c68841842082102),(526,p 0x5ad654a4a02108)] ?_
  decide +kernel

theorem step113884 : Forces 14 118 13 [1,4,9,0,11,6,0,3,12,7,0,8,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step113885 : Forces 14 118 13 [1,4,9,0,11,6,0,3,0,7,12,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step67372 : Forces 14 118 12 [1,4,9,0,11,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step113881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113882⟩, True.intro⟩, True.intro⟩, step113883⟩, True.intro⟩, step113884⟩, True.intro⟩, step113885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67373 : Forces 14 118 12 [1,4,9,0,0,6,11,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67374 : Forces 14 118 12 [1,4,9,0,0,6,0,3,11,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step67375 : Forces 14 118 12 [1,4,9,0,0,6,0,3,0,7,11,8,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35448 : Forces 14 118 11 [1,4,9,0,0,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step67370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67371⟩, step67372⟩, True.intro⟩, step67373⟩, True.intro⟩, step67374⟩, True.intro⟩, step67375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18790 : Forces 14 118 10 [1,4,9,0,0,6,0,3,0,7,0,8,2] [] Required := by
  refine advance 11 13 ?_ step35448
  decide +kernel

theorem step18791 : Forces 14 118 10 [1,4,0,9,0,6,0,3,0,7,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d96941528e622414834618830c2),(833,p 0x6cd5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step18792 : Forces 14 118 10 [1,4,0,0,9,6,0,3,0,7,0,8,2] [] Required := by
  refine priced 80 [(4,p 0x6cd5a8d9a941528e612729134618830c2),(3,p 0x6cd5a8a94941120e610728d24418820c2),(2,p 0x6cd5a8a94941120e60e728b24318818c2),(2,p 0xb5ac18c6),(4,p 0x18c6)] ?_
  decide +kernel

theorem step18793 : Forces 14 118 10 [1,4,0,0,0,6,9,3,0,7,0,8,2] [] Required := by
  refine priced 9997 [(26,p 0x6cd5a8d9a940d49c6a4c5d344818840c2),(131,p 0x6cd5a8d9a940b49c5a4c55344818840c2),(263,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(814,p 0x366ad454a4a04a4e3cd24418820c2),(236,p 0x1b2d6a2a4a503c91c318818c2)] ?_
  decide +kernel

theorem step18794 : Forces 14 118 10 [1,4,0,0,0,6,0,3,9,7,0,8,2] [] Required := by
  refine priced 9998 [(545,p 0x6cd5a86ad235682e51cc4cf34618830c2),(182,p 0x6cd5a86ad235682a51cc4cd34518828c2),(182,p 0x1b2d6a2641cc34924418820c2),(546,p 0x18c6)] ?_
  decide +kernel

theorem step18795 : Forces 14 118 10 [1,4,0,0,0,6,0,3,0,7,9,8,2] [] Required := by
  refine priced 10001 [(83,p 0x1b35282649cc44d34618830c2),(334,p 0x1729282649cc44d24418820c2),(1000,p 0x1729282241cc3cd24418820c2),(333,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9692 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step18789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18790⟩, step18791⟩, step18792⟩, True.intro⟩, step18793⟩, True.intro⟩, step18794⟩, True.intro⟩, step18795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4088 : Forces 14 118 8 [1,4,0,0,0,6,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step9685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9686⟩, step9687⟩, step9688⟩, True.intro⟩, step9689⟩, True.intro⟩, step9690⟩, True.intro⟩, step9691⟩, step9692⟩, True.intro⟩
  decide +kernel

theorem step9693 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a49cc44f34518828c2),(2,p 0x366b166d529282641cc3cd24418820c2),(2,p 0x366b1655325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9694 : Forces 14 118 9 [1,4,8,0,0,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(161,p 0x1b358b36d9a941728e62668c41862083102),(135,p 0x1b358b36d98941524e62268c41862083102),(282,p 0x1b358b36b96941324e62268c41852082902),(161,p 0x1b358b36b96941320e62268a41842082102),(81,p 0x1b358b2ea94941120e61a58841842082102),(1048,p 0x6cd62cba64a504473986922106)] ?_
  decide +kernel

theorem step18796 : Forces 14 118 10 [1,4,0,8,0,6,0,3,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18797 : Forces 14 118 10 [1,4,9,8,0,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(71,p 0xd9ac59b6cd4a0c94731320a40c51862883142),(71,p 0xd9ac59b6cd4a0a92731320a40c51862883142),(71,p 0xd9ac59b6cd4a0a92731320a40c51852882942),(23,p 0xd9ac59b6cd4a0a92731118a40a51852882942),(472,p 0xd9ac59b5cb4a0992731118a40a51852882942),(366,p 0x1b358b36a94941320e61e3148),(118,p 0x1b358b32a94941320e61a2948),(154,p 0x6cd62caa64a50447398314a),(1334,p 0x6318)] ?_
  decide +kernel

theorem step18798 : Forces 14 118 10 [1,4,0,8,9,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b6cb4a0a92730839441c834618830c2),(577,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(193,p 0xd9ac59b5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step18799 : Forces 14 118 10 [1,4,0,8,0,6,9,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ac59b5cb4a04a4e252622394824418820c2),(185,p 0x6cd62cdaa5250252722394824418820c2),(370,p 0x6cd62cdaa525025271e314824418820c2),(185,p 0x6cd62cba64a5025271e314824418820c2),(371,p 0xd9ac5954c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step18800 : Forces 14 118 10 [1,4,0,8,0,6,0,3,9,0,7,0,2] [] Required := by
  refine priced 10002 [(348,p 0xd9ac59b354918a41524e626414834618830c2),(75,p 0xd9ac59b354916a41324e622394834618830c2),(522,p 0xd9ac59b2d4916a41324e61e314824418820c2),(299,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step18801 : Forces 14 118 10 [1,4,0,8,0,6,0,3,0,9,7,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35449 : Forces 14 118 11 [1,4,0,8,0,6,0,3,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35450 : Forces 14 118 11 [1,4,10,8,0,6,0,3,0,0,7,9,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step35451 : Forces 14 118 11 [1,4,0,8,10,6,0,3,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step35452 : Forces 14 118 11 [1,4,0,8,0,6,10,3,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step35453 : Forces 14 118 11 [1,4,0,8,0,6,0,3,10,0,7,9,2] [] Required := by
  refine priced 9999 [(131,p 0x1b35491aa41728e62649483c618830c2),(163,p 0x1b35491aa41728e622414834618830c2),(65,p 0x1b35491aa41524e622414834618830c2),(164,p 0x1b35491aa41524e622414834518828c2),(653,p 0x17294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step35454 : Forces 14 118 11 [1,4,0,8,0,6,0,3,0,10,7,9,2] [] Required := by
  refine priced 10002 [(256,p 0xd9a941528e626414834618830c2),(129,p 0xd96941528e622394834618830c2),(256,p 0xb94941320e61e314824418820c2),(513,p 0xa94941320e61e314824418820c2),(128,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step18802 : Forces 14 118 10 [1,4,0,8,0,6,0,3,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step35449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35450⟩, True.intro⟩, step35451⟩, True.intro⟩, step35452⟩, True.intro⟩, step35453⟩, step35454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9695 : Forces 14 118 9 [1,4,0,8,0,6,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step18796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18797⟩, True.intro⟩, step18798⟩, True.intro⟩, step18799⟩, True.intro⟩, step18800⟩, step18801⟩, True.intro⟩, step18802⟩, True.intro⟩
  decide +kernel

theorem step9696 : Forces 14 118 9 [1,4,0,0,8,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 9999 [(66,p 0x1b358b36d9a941728e612729134618830c2),(460,p 0x1b358b36d9a941524e612729134618830c2),(132,p 0x1b358b36b94941120e610728d2c418820c2),(789,p 0xd9ac5974c94a088e730b1c318818c2),(132,p 0xd9ac5974c94a088e73091c318818c2),(263,p 0xc6305294)] ?_
  decide +kernel

theorem step9697 : Forces 14 118 9 [1,4,0,0,0,6,8,3,0,0,7,0,2] [] Required := by
  refine priced 4998 [(95,p 0x1b358b36d9a940d49c6a4c5d544818840c2),(429,p 0xd9ac59b54a4a04a4e3cd24418820c2),(238,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step9698 : Forces 14 118 9 [1,4,0,0,0,6,0,3,8,0,7,0,2] [] Required := by
  refine priced 10005 [(541,p 0x1b358b366a9235482e51cc4d134618830c2),(180,p 0x1b358b2e529229482641cc34d24418820c2),(180,p 0x1b358b2e529229482641cc34b24418820c2),(180,p 0xd9ac58a52841ce3491c318818c2),(270,p 0xd9ac58a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9699 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,8,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac5172d282641cc44d2c418820c2)] ?_
  decide +kernel

theorem step18803 : Forces 14 118 10 [1,4,0,0,0,6,0,3,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step18804 : Forces 14 118 10 [1,4,9,0,0,6,0,3,0,0,7,8,2] [] Required := by
  refine priced 16 [(1,p 0x36b94941120e61e68a41842082102),(1,p 0x2ea92941120e61a48841842082102),(1,p 0xba64a504473986922106),(1,p 0x2e992940f1ce61a2108),(2,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step67376 : Forces 14 118 12 [1,4,0,9,0,6,0,3,0,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67377 : Forces 14 118 12 [1,4,11,9,0,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step67378 : Forces 14 118 12 [1,4,0,9,11,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step67379 : Forces 14 118 12 [1,4,0,9,0,6,11,3,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step113886 : Forces 14 118 13 [1,4,0,9,0,6,0,3,11,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step113887 : Forces 14 118 13 [1,4,12,9,0,6,0,3,11,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113888 : Forces 14 118 13 [1,4,0,9,12,6,0,3,11,0,7,8,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48d520992730939441c834618830c2)] ?_
  decide +kernel

theorem step113889 : Forces 14 118 13 [1,4,0,9,0,6,12,3,11,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113890 : Forces 14 118 13 [1,4,0,9,0,6,0,3,11,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67380 : Forces 14 118 12 [1,4,0,9,0,6,0,3,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step113886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113887⟩, True.intro⟩, step113888⟩, True.intro⟩, step113889⟩, True.intro⟩, True.intro⟩, step113890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67381 : Forces 14 118 12 [1,4,0,9,0,6,0,3,0,11,7,8,2] [] Required := by
  refine priced 10002 [(68,p 0xd9a941728e626414834618830c2),(272,p 0xd9a941524e622414834618830c2),(68,p 0xd9a941524e62241482c518828c2),(885,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35455 : Forces 14 118 11 [1,4,0,9,0,6,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step67376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67377⟩, True.intro⟩, step67378⟩, True.intro⟩, step67379⟩, True.intro⟩, step67380⟩, step67381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18805 : Forces 14 118 10 [1,4,0,9,0,6,0,3,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step35455
  decide +kernel

theorem step18806 : Forces 14 118 10 [1,4,0,0,9,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step18807 : Forces 14 118 10 [1,4,0,0,0,6,9,3,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step67382 : Forces 14 118 12 [1,4,0,0,0,6,0,3,9,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67383 : Forces 14 118 12 [1,4,11,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step150804 : Forces 14 118 14 [1,4,0,11,0,6,0,3,9,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150805 : Forces 14 118 14 [1,4,13,11,0,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150806 : Forces 14 118 14 [1,4,0,11,13,6,0,3,9,0,7,8,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step150807 : Forces 14 118 14 [1,4,0,11,0,6,13,3,9,0,7,8,2] [] Required := by
  refine priced 10000 [(278,p 0xd9aa48d5205a8e2d4626494834618830c2),(555,p 0x365a922d4822314824418820c2),(1111,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150808 : Forces 14 118 14 [1,4,0,11,0,6,0,3,9,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step113891 : Forces 14 118 13 [1,4,0,11,0,6,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step150804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150805⟩, True.intro⟩, step150806⟩, True.intro⟩, step150807⟩, True.intro⟩, True.intro⟩, step150808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67384 : Forces 14 118 12 [1,4,0,11,0,6,0,3,9,0,7,8,2] [] Required := by
  refine advance 7 9 ?_ step113891
  decide +kernel

theorem step67385 : Forces 14 118 12 [1,4,0,0,11,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step67386 : Forces 14 118 12 [1,4,0,0,0,6,11,3,9,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step67387 : Forces 14 118 12 [1,4,0,0,0,6,0,3,9,11,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35456 : Forces 14 118 11 [1,4,0,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step67382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67383⟩, step67384⟩, step67385⟩, True.intro⟩, step67386⟩, True.intro⟩, True.intro⟩, step67387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18808 : Forces 14 118 10 [1,4,0,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step35456
  decide +kernel

theorem step18809 : Forces 14 118 10 [1,4,0,0,0,6,0,3,0,9,7,8,2] [] Required := by
  refine priced 10001 [(83,p 0x1b35282649cc44d34618830c2),(334,p 0x1729282649cc44d24418820c2),(1000,p 0x1729282241cc3cd24418820c2),(333,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9700 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step18803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18804⟩, step18805⟩, step18806⟩, True.intro⟩, step18807⟩, True.intro⟩, step18808⟩, step18809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4089 : Forces 14 118 8 [1,4,0,0,0,6,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step9693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9694⟩, step9695⟩, step9696⟩, True.intro⟩, step9697⟩, True.intro⟩, step9698⟩, step9699⟩, True.intro⟩, step9700⟩, True.intro⟩
  decide +kernel

theorem step9701 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118

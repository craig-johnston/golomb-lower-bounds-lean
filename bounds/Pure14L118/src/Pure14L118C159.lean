import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2922 : Forces 14 118 8 [1,0,0,0,0,6,0,0,0,4,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d754939889e6962882),(2,p 0x366ad45554c839879a4922082),(2,p 0x6ad64d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13722 : Forces 14 118 10 [1,7,0,0,0,6,0,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step26585 : Forces 14 118 11 [1,7,9,0,0,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step26586 : Forces 14 118 11 [1,7,9,10,0,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daea9273111ca40c51852882942),(1,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step26587 : Forces 14 118 11 [1,7,9,0,10,6,0,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step26588 : Forces 14 118 11 [1,7,9,0,0,6,10,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step49121 : Forces 14 118 12 [1,7,9,0,0,6,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49122 : Forces 14 118 12 [1,7,9,11,0,6,0,10,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step49123 : Forces 14 118 12 [1,7,9,0,11,6,0,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step49124 : Forces 14 118 12 [1,7,9,0,0,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step49125 : Forces 14 118 12 [1,7,9,0,0,6,0,10,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41524e62278c41852082902)] ?_
  decide +kernel

theorem step49126 : Forces 14 118 12 [1,7,9,0,0,6,0,10,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26589 : Forces 14 118 11 [1,7,9,0,0,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49122⟩, step49123⟩, True.intro⟩, step49124⟩, True.intro⟩, step49125⟩, True.intro⟩, step49126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26590 : Forces 14 118 11 [1,7,9,0,0,6,0,0,10,4,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x6cd5a86ad265528e62278c41852082902),(2,p 0x6cd5a86ad25d524e62278c41852082902),(1,p 0x6cd5a86ad255520e61e68a41842082102),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step26591 : Forces 14 118 11 [1,7,9,0,0,6,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step13723 : Forces 14 118 10 [1,7,9,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26586⟩, step26587⟩, True.intro⟩, step26588⟩, step26589⟩, step26590⟩, True.intro⟩, step26591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13724 : Forces 14 118 10 [1,7,0,9,0,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step26592 : Forces 14 118 11 [1,7,0,0,9,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step49127 : Forces 14 118 12 [1,7,10,0,9,6,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step49128 : Forces 14 118 12 [1,7,10,11,9,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step49129 : Forces 14 118 12 [1,7,10,0,9,6,11,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step87225 : Forces 14 118 13 [1,7,10,0,9,6,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87226 : Forces 14 118 13 [1,7,10,12,9,6,0,11,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step87227 : Forces 14 118 13 [1,7,10,0,9,6,12,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step87228 : Forces 14 118 13 [1,7,10,0,9,6,0,11,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87229 : Forces 14 118 13 [1,7,10,0,9,6,0,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step49130 : Forces 14 118 12 [1,7,10,0,9,6,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87226⟩, True.intro⟩, True.intro⟩, step87227⟩, True.intro⟩, step87228⟩, True.intro⟩, step87229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49131 : Forces 14 118 12 [1,7,10,0,9,6,0,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step49132 : Forces 14 118 12 [1,7,10,0,9,6,0,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step26593 : Forces 14 118 11 [1,7,10,0,9,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49128⟩, True.intro⟩, True.intro⟩, step49129⟩, step49130⟩, step49131⟩, True.intro⟩, step49132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26594 : Forces 14 118 11 [1,7,0,10,9,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8daea90730839439c834518828c2)] ?_
  decide +kernel

theorem step26595 : Forces 14 118 11 [1,7,0,0,9,6,10,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(162,p 0x6cd5a8db2520e29061282913c618830c2),(54,p 0x6cd5a8db2520e290610828f34518828c2),(487,p 0x6cd5a8daa520e250610828f34518828c2),(540,p 0x366ad4555210710830b24318818c2)] ?_
  decide +kernel

theorem step26596 : Forces 14 118 11 [1,7,0,0,9,6,0,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(46,p 0x6cd5a8a94941324e610728d2c418820c2),(139,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step26597 : Forces 14 118 11 [1,7,0,0,9,6,0,0,10,4,0,2,3] [] Required := by
  refine priced 80 [(1,p 0x6cd5a86ad26d528e612728f34518828c2),(5,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x6cd5a86ad255524e60e728d2c418820c2),(2,p 0x739c18c6)] ?_
  decide +kernel

theorem step26598 : Forces 14 118 11 [1,7,0,0,9,6,0,0,0,4,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step13725 : Forces 14 118 10 [1,7,0,0,9,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26593⟩, step26594⟩, True.intro⟩, True.intro⟩, step26595⟩, step26596⟩, step26597⟩, True.intro⟩, step26598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26599 : Forces 14 118 11 [1,7,0,0,0,6,9,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step49133 : Forces 14 118 12 [1,7,10,0,0,6,9,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step49134 : Forces 14 118 12 [1,7,10,11,0,6,9,0,0,4,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x366ad46d529071483111ca40c51852882942),(454,p 0xd9ab51754941c420c3c62902946),(455,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step49135 : Forces 14 118 12 [1,7,10,0,11,6,9,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step49136 : Forces 14 118 12 [1,7,10,0,0,6,9,11,0,4,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x366ad46ca4a0524e29262278c41852082902),(392,p 0x1b356a2a525025271e68841842082102),(393,p 0x366ad454a4a07962106)] ?_
  decide +kernel

theorem step49137 : Forces 14 118 12 [1,7,10,0,0,6,9,0,11,4,0,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step49138 : Forces 14 118 12 [1,7,10,0,0,6,9,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step26600 : Forces 14 118 11 [1,7,10,0,0,6,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49134⟩, step49135⟩, True.intro⟩, True.intro⟩, step49136⟩, step49137⟩, True.intro⟩, step49138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26601 : Forces 14 118 11 [1,7,0,10,0,6,9,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e21062239482c418820c2),(444,p 0x6cd5a8aaa4a0e21061e314824418820c2),(222,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step26602 : Forces 14 118 11 [1,7,0,0,10,6,9,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daa520e290610828f34518828c2),(222,p 0x366ad4555210710830d24418820c2),(444,p 0x366ad4555210710830b24318818c2)] ?_
  decide +kernel

theorem step26603 : Forces 14 118 11 [1,7,0,0,0,6,9,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x6cd5a8d94940a49c524c44f34518828c2),(392,p 0x366ad454a4a04a4e3cd24418820c2),(393,p 0x1b356a2a52503cb24318818c2)] ?_
  decide +kernel

theorem step26604 : Forces 14 118 11 [1,7,0,0,0,6,9,0,10,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step26605 : Forces 14 118 11 [1,7,0,0,0,6,9,0,0,4,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step13726 : Forces 14 118 10 [1,7,0,0,0,6,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26600⟩, step26601⟩, step26602⟩, True.intro⟩, True.intro⟩, step26603⟩, step26604⟩, True.intro⟩, step26605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26606 : Forces 14 118 11 [1,7,0,0,0,6,0,9,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step49139 : Forces 14 118 12 [1,7,10,0,0,6,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49140 : Forces 14 118 12 [1,7,10,11,0,6,0,9,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step49141 : Forces 14 118 12 [1,7,10,0,11,6,0,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step49142 : Forces 14 118 12 [1,7,10,0,0,6,11,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step49143 : Forces 14 118 12 [1,7,10,0,0,6,0,9,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41524e62278c41852082902)] ?_
  decide +kernel

theorem step49144 : Forces 14 118 12 [1,7,10,0,0,6,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step26607 : Forces 14 118 11 [1,7,10,0,0,6,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49140⟩, step49141⟩, True.intro⟩, step49142⟩, True.intro⟩, step49143⟩, True.intro⟩, step49144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26608 : Forces 14 118 11 [1,7,0,10,0,6,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(96,p 0x6cd5a8d9a941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834518828c2),(193,p 0x6cd5a8d98941528e622394834518828c2),(192,p 0x6cd5a8a94941320e61e31482c418820c2),(385,p 0x6cd5a8a94941320e61e314824418820c2),(192,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26609 : Forces 14 118 11 [1,7,0,0,10,6,0,9,0,4,0,2,3] [] Required := by
  refine priced 204 [(8,p 0x6cd5a8d9a941528e61272913c618830c2),(2,p 0x6cd5a8d9a941528e610728f34618830c2),(1,p 0x6cd5a8a94941120e60e728d24418820c2),(13,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step49145 : Forces 14 118 12 [1,7,0,0,0,6,10,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step49146 : Forces 14 118 12 [1,7,11,0,0,6,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step49147 : Forces 14 118 12 [1,7,0,11,0,6,10,9,0,4,0,2,3] [] Required := by
  refine priced 10006 [(152,p 0x366ad46cd4a0524e292622414834518828c2),(303,p 0x366ad46ca4a0524e292622394834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step49148 : Forces 14 118 12 [1,7,0,0,11,6,10,9,0,4,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(778,p 0xd9ab515292812938d24418820c2),(222,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step49149 : Forces 14 118 12 [1,7,0,0,0,6,10,9,11,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step49150 : Forces 14 118 12 [1,7,0,0,0,6,10,9,0,4,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step26610 : Forces 14 118 11 [1,7,0,0,0,6,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49146⟩, step49147⟩, step49148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49149⟩, True.intro⟩, step49150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26611 : Forces 14 118 11 [1,7,0,0,0,6,0,9,10,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad235682a51cc4cf34518828c2)] ?_
  decide +kernel

theorem step26612 : Forces 14 118 11 [1,7,0,0,0,6,0,9,0,4,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step13727 : Forces 14 118 10 [1,7,0,0,0,6,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26607⟩, step26608⟩, step26609⟩, True.intro⟩, step26610⟩, True.intro⟩, step26611⟩, True.intro⟩, step26612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13728 : Forces 14 118 10 [1,7,0,0,0,6,0,0,9,4,0,2,3] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a4caa51cc44f34518828c2),(2,p 0xd9ab50d5a4baa49cc44f34518828c2),(1,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step13729 : Forces 14 118 10 [1,7,0,0,0,6,0,0,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6501 : Forces 14 118 9 [1,7,0,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13723⟩, step13724⟩, step13725⟩, True.intro⟩, step13726⟩, step13727⟩, step13728⟩, True.intro⟩, step13729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2923 : Forces 14 118 8 [1,7,0,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6501
  decide +kernel

theorem step6502 : Forces 14 118 9 [1,0,7,0,0,6,0,0,0,4,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26613 : Forces 14 118 11 [1,8,7,0,0,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step26614 : Forces 14 118 11 [1,8,7,10,0,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daea9273111ca40c51852882942),(1,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step26615 : Forces 14 118 11 [1,8,7,0,10,6,0,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step26616 : Forces 14 118 11 [1,8,7,0,0,6,10,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step49151 : Forces 14 118 12 [1,8,7,0,0,6,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49152 : Forces 14 118 12 [1,8,7,11,0,6,0,10,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87230 : Forces 14 118 13 [1,8,7,0,11,6,0,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87231 : Forces 14 118 13 [1,8,7,12,11,6,0,10,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step133098 : Forces 14 118 14 [1,8,7,0,11,6,12,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133099 : Forces 14 118 14 [1,8,7,13,11,6,12,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step133100 : Forces 14 118 14 [1,8,7,0,11,6,12,10,13,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step133101 : Forces 14 118 14 [1,8,7,0,11,6,12,10,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87232 : Forces 14 118 13 [1,8,7,0,11,6,12,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133100⟩, True.intro⟩, step133101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87233 : Forces 14 118 13 [1,8,7,0,11,6,0,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87234 : Forces 14 118 13 [1,8,7,0,11,6,0,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step49153 : Forces 14 118 12 [1,8,7,0,11,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87231⟩, True.intro⟩, True.intro⟩, step87232⟩, True.intro⟩, step87233⟩, True.intro⟩, step87234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87235 : Forces 14 118 13 [1,8,7,0,0,6,11,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87236 : Forces 14 118 13 [1,8,7,12,0,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step133102 : Forces 14 118 14 [1,8,7,0,12,6,11,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133103 : Forces 14 118 14 [1,8,7,13,12,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step133104 : Forces 14 118 14 [1,8,7,0,12,6,11,10,13,4,0,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step133105 : Forces 14 118 14 [1,8,7,0,12,6,11,10,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step87237 : Forces 14 118 13 [1,8,7,0,12,6,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133104⟩, True.intro⟩, step133105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87238 : Forces 14 118 13 [1,8,7,0,0,6,11,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step87239 : Forces 14 118 13 [1,8,7,0,0,6,11,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step49154 : Forces 14 118 12 [1,8,7,0,0,6,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87236⟩, step87237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87238⟩, True.intro⟩, step87239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49155 : Forces 14 118 12 [1,8,7,0,0,6,0,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step49156 : Forces 14 118 12 [1,8,7,0,0,6,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26617 : Forces 14 118 11 [1,8,7,0,0,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49152⟩, step49153⟩, True.intro⟩, step49154⟩, True.intro⟩, step49155⟩, True.intro⟩, step49156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26618 : Forces 14 118 11 [1,8,7,0,0,6,0,0,10,4,0,2,3] [] Required := by
  refine priced 51 [(2,p 0x6cd5a86ad265528e62278c41852082902),(2,p 0x6cd5a86ad25d524e62278c41852082902),(1,p 0x6cd5a86ad255520e61e68a41842082102),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step26619 : Forces 14 118 11 [1,8,7,0,0,6,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13730 : Forces 14 118 10 [1,8,7,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26614⟩, step26615⟩, True.intro⟩, step26616⟩, step26617⟩, step26618⟩, True.intro⟩, step26619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6503 : Forces 14 118 9 [1,8,7,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13730
  decide +kernel

theorem step6504 : Forces 14 118 9 [1,0,7,8,0,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step6505 : Forces 14 118 9 [1,0,7,0,8,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(385,p 0xd9ab51b6d528e612728f1c831a3082),(256,p 0xd9ab51b55524e610728d1883162882),(128,p 0xd9ab51555120e610728d1483122082),(385,p 0xd9ab5154d120e60e728b10830e1882)] ?_
  decide +kernel

theorem step6506 : Forces 14 118 9 [1,0,7,0,0,6,8,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0xd9ab51b54a41c520c44f1883162882),(345,p 0xd9ab51b54a41c4a0c44f1883162882),(344,p 0xd9ab51554941c420c3cb1083122082),(345,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6507 : Forces 14 118 9 [1,0,7,0,0,6,0,8,0,4,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xd9ab51b35282a51cc4d11c831a3082),(238,p 0xd9ab51b35282a51cc4cf18831a3082),(555,p 0xd9ab51529282641cc3cd1083122082),(80,p 0xd9ab51529282241cc3cd1083122082),(238,p 0xd9ab51529282241cc3cb10830e1882)] ?_
  decide +kernel

theorem step6508 : Forces 14 118 9 [1,0,7,0,0,6,0,0,8,4,0,2,3] [] Required := by
  refine priced 10004 [(127,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(506,p 0xd9ab50d5a4baa49cc44f1883162882),(380,p 0xd9ab50d5a4aaa49cc3cd1483122082),(126,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step6509 : Forces 14 118 9 [1,0,7,0,0,6,0,0,0,4,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2924 : Forces 14 118 8 [1,0,7,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step6502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6503⟩, True.intro⟩, step6504⟩, step6505⟩, True.intro⟩, step6506⟩, step6507⟩, step6508⟩, True.intro⟩, step6509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2925 : Forces 14 118 8 [1,0,0,7,0,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa49cc4472906962882),(1,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step2926 : Forces 14 118 8 [1,0,0,0,7,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 10005 [(556,p 0x1b356a36daa51cc24e51e79a3082),(555,p 0x1b356a2a9a241cc1ce51a48e1882),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step2927 : Forces 14 118 8 [1,0,0,0,0,6,7,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(235,p 0x1b356a36a94838941889e6922082),(589,p 0x1b356a32a94838941889e6922082),(117,p 0x1b356a32a92838941889e6922082),(59,p 0x1b356a32a92838941879a4922082),(59,p 0x1b356a2aa92838841879a4922082),(59,p 0x1b356a2aa9283884187964922082),(176,p 0x1b356a2a890838841879648e1882),(706,p 0x38a1082)] ?_
  decide +kernel

theorem step2928 : Forces 14 118 8 [1,0,0,0,0,6,0,7,0,4,0,2,3] [] Required := by
  refine priced 9998 [(347,p 0x1b356a366a5054a39899e69a3082),(70,p 0x1b356a2a52504c839889a4922082),(764,p 0x1b356a2a52504c839879a4922082),(69,p 0x1b356a2a52504c839879a48e1882),(69,p 0x1b356a2a525044839879648e1882),(278,p 0x529438a1082)] ?_
  decide +kernel

theorem step2929 : Forces 14 118 8 [1,0,0,0,0,6,0,0,7,4,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b54a39899e6962882),(578,p 0x1b356a1ab49754939889e6962882),(144,p 0x1b356a1ab49754939889a6962882),(116,p 0x1b356a1ab4954c83987964922082),(29,p 0x4cf1ce61238e1882),(433,p 0x739c38a1082)] ?_
  decide +kernel

theorem step2930 : Forces 14 118 8 [1,0,0,0,0,6,0,0,0,4,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d754939889e6962882),(2,p 0x5554c839879a4922082),(2,p 0x4d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1445 : Forces 14 118 7 [1,0,0,0,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step2922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2923⟩, step2924⟩, step2925⟩, step2926⟩, True.intro⟩, step2927⟩, step2928⟩, step2929⟩, True.intro⟩, step2930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2931 : Forces 14 118 8 [1,0,0,0,0,0,6,0,0,4,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d729072689e6962882),(2,p 0x366ad455525072279a4922082),(2,p 0x6ad64d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13731 : Forces 14 118 10 [1,7,0,0,0,0,6,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step26620 : Forces 14 118 11 [1,7,9,0,0,0,6,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step26621 : Forces 14 118 11 [1,7,9,10,0,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e4d11ca40c51852882942),(1,p 0xd9ab51554941c89e3148)] ?_
  decide +kernel

theorem step49157 : Forces 14 118 12 [1,7,9,0,10,0,6,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step49158 : Forces 14 118 12 [1,7,9,11,10,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step49159 : Forces 14 118 12 [1,7,9,0,10,11,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step49160 : Forces 14 118 12 [1,7,9,0,10,0,6,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step49161 : Forces 14 118 12 [1,7,9,0,10,0,6,0,11,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step49162 : Forces 14 118 12 [1,7,9,0,10,0,6,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26622 : Forces 14 118 11 [1,7,9,0,10,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49158⟩, True.intro⟩, step49159⟩, True.intro⟩, step49160⟩, step49161⟩, True.intro⟩, step49162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26623 : Forces 14 118 11 [1,7,9,0,0,10,6,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step26624 : Forces 14 118 11 [1,7,9,0,0,0,6,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step26625 : Forces 14 118 11 [1,7,9,0,0,0,6,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c9a278a41852082902),(370,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step26626 : Forces 14 118 11 [1,7,9,0,0,0,6,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step13732 : Forces 14 118 10 [1,7,9,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26621⟩, step26622⟩, step26623⟩, True.intro⟩, step26624⟩, step26625⟩, True.intro⟩, step26626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13733 : Forces 14 118 10 [1,7,0,9,0,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step13734 : Forces 14 118 10 [1,7,0,0,9,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(405,p 0xd9ab51b54a41c990628f34518828c2),(136,p 0xd9ab51b54a41c890628f2c518828c2),(540,p 0xd9ab51954a41c890628d2c418820c2),(135,p 0xd9ab5154c841c88e628b24318818c2),(406,p 0x10840631818c6)] ?_
  decide +kernel

theorem step13735 : Forces 14 118 10 [1,7,0,0,0,9,6,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f34518828c2),(333,p 0xd9ab51554941c420c3cb24418820c2),(333,p 0xd9ab5154c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step13736 : Forces 14 118 10 [1,7,0,0,0,0,6,9,0,4,0,2,3] [] Required := by
  refine priced 9998 [(227,p 0xd9ab51b352814939344f2c518828c2),(985,p 0xd9ab515292814939144d2c418820c2),(76,p 0xd9ab51529281293913cb24418820c2),(76,p 0xd9ab51529281293913cb24318818c2),(75,p 0xd9ab515292812939134b24318818c2)] ?_
  decide +kernel

theorem step13737 : Forces 14 118 10 [1,7,0,0,0,0,6,0,9,4,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step13738 : Forces 14 118 10 [1,7,0,0,0,0,6,0,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f34518828c2),(2,p 0x2aa9283913cd24418820c2),(2,p 0x26990838f3491c318818c2)] ?_
  decide +kernel

theorem step6510 : Forces 14 118 9 [1,7,0,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13732⟩, step13733⟩, step13734⟩, step13735⟩, True.intro⟩, step13736⟩, step13737⟩, True.intro⟩, step13738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2932 : Forces 14 118 8 [1,7,0,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6510
  decide +kernel

theorem step2933 : Forces 14 118 8 [1,0,7,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(513,p 0x1b356a36a94839344f1883162882),(256,p 0x1b356a36a94839144d1483122082),(513,p 0x1b356a2aa9283913cb1083122082),(256,p 0x10840d14a50a1082),(257,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2934 : Forces 14 118 8 [1,0,0,7,0,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b9483934472906962882),(1,p 0x1b356a2aa9283913c62904922082)] ?_
  decide +kernel

theorem step2935 : Forces 14 118 8 [1,0,0,0,7,0,6,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(175,p 0x1b356a36a94839320c51e6962882),(702,p 0x1b356a36a94839320c51e5962882),(176,p 0x1b356a2a992839120c51648e1882),(175,p 0x1b356a2a99083911cc51648e1882),(351,p 0x842038a1082),(175,p 0x38a1082)] ?_
  decide +kernel

theorem step2936 : Forces 14 118 8 [1,0,0,0,0,7,6,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(235,p 0x1b356a36a94838941889e6922082),(589,p 0x1b356a32a94838941889e6922082),(117,p 0x1b356a32a92838941889e6922082),(59,p 0x1b356a32a92838941879a4922082),(59,p 0x1b356a2aa92838841879a4922082),(59,p 0x1b356a2aa9283884187964922082),(176,p 0x1b356a2a890838841879648e1882),(706,p 0x38a1082)] ?_
  decide +kernel

theorem step2937 : Forces 14 118 8 [1,0,0,0,0,0,6,7,0,4,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x1b356a365a5029272689e6962882),(303,p 0x1b356a2a525029272289a5922082),(151,p 0x1b356a2a525029272289a4922082),(303,p 0x1b356a2a52502527227964922082),(152,p 0x1b356a2a525025272279648e1882)] ?_
  decide +kernel

theorem step2938 : Forces 14 118 8 [1,0,0,0,0,0,6,0,7,4,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b29072a99e6962882),(578,p 0x1b356a1ab49729072689e6962882),(144,p 0x1b356a1ab49729072689a6962882),(116,p 0x1b356a1ab4952507227964922082),(29,p 0x4a101cc61238e1882),(433,p 0x631838a1082)] ?_
  decide +kernel

theorem step2939 : Forces 14 118 8 [1,0,0,0,0,0,6,0,0,4,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d729072689e6962882),(2,p 0x55525072279a4922082),(2,p 0x4d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1446 : Forces 14 118 7 [1,0,0,0,0,0,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step2931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2932⟩, step2933⟩, step2934⟩, step2935⟩, step2936⟩, True.intro⟩, step2937⟩, step2938⟩, True.intro⟩, step2939⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

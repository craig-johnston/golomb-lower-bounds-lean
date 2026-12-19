import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9725 : Forces 14 118 9 [1,4,0,0,0,0,0,3,0,6,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step35506 : Forces 14 118 11 [1,4,8,0,0,0,0,3,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step35507 : Forces 14 118 11 [1,4,8,10,0,0,0,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(444,p 0x6cd5a8b96941545118a40a51852882942),(112,p 0x6cd5a8b96941544f18a40a51852882942),(333,p 0x6cd5a8a94941544f18a40a51852882942),(111,p 0x6cd5a8a94941544d14a40a51852882942),(444,p 0xd9ab51529282689a2948),(223,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step67455 : Forces 14 118 12 [1,4,8,0,10,0,0,3,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67456 : Forces 14 118 12 [1,4,8,11,10,0,0,3,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step168424 : Forces 14 118 15 [1,4,8,0,10,11,0,3,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168425 : Forces 14 118 15 [1,4,8,14,10,11,0,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step177758 : Forces 14 118 16 [1,4,8,0,10,11,14,3,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177759 : Forces 14 118 16 [1,4,8,15,10,11,14,3,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step177760 : Forces 14 118 16 [1,4,8,0,10,11,14,3,15,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177761 : Forces 14 118 16 [1,4,8,0,10,11,14,3,0,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step168426 : Forces 14 118 15 [1,4,8,0,10,11,14,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step177758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177760⟩, True.intro⟩, step177761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168427 : Forces 14 118 15 [1,4,8,0,10,11,0,3,14,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48d5a0a94730839468c41852082902),(1,p 0x1b356a16b48b5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step168428 : Forces 14 118 15 [1,4,8,0,10,11,0,3,0,6,14,7,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step150823 : Forces 14 118 14 [1,4,8,0,10,11,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step168424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168425⟩, True.intro⟩, True.intro⟩, step168426⟩, True.intro⟩, step168427⟩, True.intro⟩, step168428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113950 : Forces 14 118 13 [1,4,8,0,10,11,0,3,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step150823
  decide +kernel

theorem step67457 : Forces 14 118 12 [1,4,8,0,10,11,0,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step113950
  decide +kernel

theorem step67458 : Forces 14 118 12 [1,4,8,0,10,0,11,3,0,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0524e4c831468a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67459 : Forces 14 118 12 [1,4,8,0,10,0,0,3,11,6,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x366ad435691ab41554931468c41862083102),(1,p 0x366ad4356918b41554931468c41852082902),(1,p 0x366ad4356918b4154c931468c41852082902),(2,p 0x366ad42d6916b41344831468a41852082902),(2,p 0x22318c)] ?_
  decide +kernel

theorem step67460 : Forces 14 118 12 [1,4,8,0,10,0,0,3,0,6,11,7,2] [] Required := by
  refine priced 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35508 : Forces 14 118 11 [1,4,8,0,10,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step67455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67456⟩, True.intro⟩, step67457⟩, step67458⟩, True.intro⟩, step67459⟩, True.intro⟩, step67460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67461 : Forces 14 118 12 [1,4,8,0,0,10,0,3,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67462 : Forces 14 118 12 [1,4,8,11,0,10,0,3,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step168429 : Forces 14 118 15 [1,4,8,0,11,10,0,3,0,6,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168430 : Forces 14 118 15 [1,4,8,14,11,10,0,3,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step177762 : Forces 14 118 16 [1,4,8,0,11,10,14,3,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177763 : Forces 14 118 16 [1,4,8,15,11,10,14,3,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step177764 : Forces 14 118 16 [1,4,8,0,11,10,14,3,15,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177765 : Forces 14 118 16 [1,4,8,0,11,10,14,3,0,6,15,7,2] [] Required := by
  refine collision 5 7 10 13 24 ?_
  decide +kernel

theorem step168431 : Forces 14 118 15 [1,4,8,0,11,10,14,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step177762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177764⟩, True.intro⟩, step177765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168432 : Forces 14 118 15 [1,4,8,0,11,10,0,3,14,6,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x1b356a1ab48d5a0a94730839468c41852082902),(2,p 0x1b356a16b48b5a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step168433 : Forces 14 118 15 [1,4,8,0,11,10,0,3,0,6,14,7,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step150824 : Forces 14 118 14 [1,4,8,0,11,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step168429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168430⟩, True.intro⟩, True.intro⟩, step168431⟩, True.intro⟩, step168432⟩, True.intro⟩, step168433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113951 : Forces 14 118 13 [1,4,8,0,11,10,0,3,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step150824
  decide +kernel

theorem step67463 : Forces 14 118 12 [1,4,8,0,11,10,0,3,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step113951
  decide +kernel

theorem step67464 : Forces 14 118 12 [1,4,8,0,0,10,11,3,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a525025271e58841842082102),(1,p 0x1b2d6a2a525025271a58841842082102),(3,p 0x294a)] ?_
  decide +kernel

theorem step67465 : Forces 14 118 12 [1,4,8,0,0,10,0,3,11,6,0,7,2] [] Required := by
  refine priced 10004 [(663,p 0x366ad435691ab41528e62668c41862083102),(301,p 0xd9ab51320e61a58841842082102),(241,p 0x5ad64c83986922106)] ?_
  decide +kernel

theorem step67466 : Forces 14 118 12 [1,4,8,0,0,10,0,3,0,6,11,7,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35509 : Forces 14 118 11 [1,4,8,0,0,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step67461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67462⟩, step67463⟩, True.intro⟩, step67464⟩, True.intro⟩, step67465⟩, True.intro⟩, step67466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35510 : Forces 14 118 11 [1,4,8,0,0,0,10,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35511 : Forces 14 118 11 [1,4,8,0,0,0,0,3,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step35512 : Forces 14 118 11 [1,4,8,0,0,0,0,3,0,6,10,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1529282689e68841842082102),(714,p 0x54a4a089a5922106)] ?_
  decide +kernel

theorem step18837 : Forces 14 118 10 [1,4,8,0,0,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step35506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35507⟩, step35508⟩, step35509⟩, step35510⟩, True.intro⟩, step35511⟩, True.intro⟩, step35512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9726 : Forces 14 118 9 [1,4,8,0,0,0,0,3,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18837
  decide +kernel

theorem step9727 : Forces 14 118 9 [1,4,0,8,0,0,0,3,0,6,0,7,2] [] Required := by
  refine priced 10000 [(106,p 0xd9ab51b35282eaa6414834618830c2),(27,p 0xd9ab51b35282aaa2414834618830c2),(213,p 0xd9ab51b35282a9a2414834518828c2),(159,p 0xd9ab5172d282a9a241482c518828c2),(373,p 0xd9ab51529282689e31482c418820c2),(372,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step35513 : Forces 14 118 11 [1,4,0,0,8,0,0,3,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67467 : Forces 14 118 12 [1,4,10,0,8,0,0,3,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67468 : Forces 14 118 12 [1,4,10,11,8,0,0,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step113952 : Forces 14 118 13 [1,4,10,0,8,11,0,3,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113953 : Forces 14 118 13 [1,4,10,12,8,11,0,3,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113954 : Forces 14 118 13 [1,4,10,0,8,11,12,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113955 : Forces 14 118 13 [1,4,10,0,8,11,0,3,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step113956 : Forces 14 118 13 [1,4,10,0,8,11,0,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step67469 : Forces 14 118 12 [1,4,10,0,8,11,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step113952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113953⟩, True.intro⟩, True.intro⟩, step113954⟩, True.intro⟩, step113955⟩, True.intro⟩, step113956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67470 : Forces 14 118 12 [1,4,10,0,8,0,11,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67471 : Forces 14 118 12 [1,4,10,0,8,0,0,3,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67472 : Forces 14 118 12 [1,4,10,0,8,0,0,3,0,6,11,7,2] [] Required := by
  refine priced 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35514 : Forces 14 118 11 [1,4,10,0,8,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step67467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67468⟩, True.intro⟩, step67469⟩, step67470⟩, True.intro⟩, step67471⟩, True.intro⟩, step67472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35515 : Forces 14 118 11 [1,4,0,10,8,0,0,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(147,p 0x6cd5a8d9a9415549314418834618830c2),(257,p 0x6cd5a8d9a94154c831441882c518828c2),(37,p 0x6cd5a8b96941544831441882c518828c2),(313,p 0x6cd5a8b96941344831431882c518828c2),(36,p 0x6cd5a8b94941344831431882c518828c2),(350,p 0x6cd5a8a94941344831431882c418820c2)] ?_
  decide +kernel

theorem step67473 : Forces 14 118 12 [1,4,0,0,8,10,0,3,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113957 : Forces 14 118 13 [1,4,11,0,8,10,0,3,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113958 : Forces 14 118 13 [1,4,11,12,8,10,0,3,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113959 : Forces 14 118 13 [1,4,11,0,8,10,12,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113960 : Forces 14 118 13 [1,4,11,0,8,10,0,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step113961 : Forces 14 118 13 [1,4,11,0,8,10,0,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step67474 : Forces 14 118 12 [1,4,11,0,8,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step113957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113958⟩, True.intro⟩, True.intro⟩, step113959⟩, True.intro⟩, step113960⟩, True.intro⟩, step113961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67475 : Forces 14 118 12 [1,4,0,11,8,10,0,3,0,6,0,7,2] [] Required := by
  refine priced 5001 [(349,p 0x366ad46cd4a0a92730839441c834618830c2),(116,p 0x1b356a2a525044839841ca2c418820c2)] ?_
  decide +kernel

theorem step67476 : Forces 14 118 12 [1,4,0,0,8,10,11,3,0,6,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x366ad46cd4a05a4e292614929134618830c2),(991,p 0xd9ab515292812938d24418820c2),(90,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step67477 : Forces 14 118 12 [1,4,0,0,8,10,0,3,11,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step67478 : Forces 14 118 12 [1,4,0,0,8,10,0,3,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step35516 : Forces 14 118 11 [1,4,0,0,8,10,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step67473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67474⟩, step67475⟩, True.intro⟩, True.intro⟩, step67476⟩, True.intro⟩, step67477⟩, True.intro⟩, step67478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35517 : Forces 14 118 11 [1,4,0,0,8,0,10,3,0,6,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8b96940a49c890628d2c418820c2),(715,p 0x6cd5a8a94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step35518 : Forces 14 118 11 [1,4,0,0,8,0,0,3,10,6,0,7,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step35519 : Forces 14 118 11 [1,4,0,0,8,0,0,3,0,6,10,7,2] [] Required := by
  refine priced 7 [(1,p 0x172d2826890628d2c418820c2)] ?_
  decide +kernel

theorem step18838 : Forces 14 118 10 [1,4,0,0,8,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step35513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35514⟩, step35515⟩, True.intro⟩, step35516⟩, step35517⟩, True.intro⟩, step35518⟩, True.intro⟩, step35519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9728 : Forces 14 118 9 [1,4,0,0,8,0,0,3,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18838
  decide +kernel

theorem step35520 : Forces 14 118 11 [1,4,0,0,0,8,0,3,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step67479 : Forces 14 118 12 [1,4,10,0,0,8,0,3,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67480 : Forces 14 118 12 [1,4,10,11,0,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10000 [(353,p 0x366ad46cd4a0a94731320a40c51862883142),(118,p 0xd9ab51729282641cc3c62902946),(705,p 0x6cd5a8a94941320e61e3148),(118,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step113962 : Forces 14 118 13 [1,4,10,0,11,8,0,3,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113963 : Forces 14 118 13 [1,4,10,12,11,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step113964 : Forces 14 118 13 [1,4,10,0,11,8,12,3,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113965 : Forces 14 118 13 [1,4,10,0,11,8,0,3,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step113966 : Forces 14 118 13 [1,4,10,0,11,8,0,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step67481 : Forces 14 118 12 [1,4,10,0,11,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step113962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113963⟩, True.intro⟩, True.intro⟩, step113964⟩, True.intro⟩, step113965⟩, True.intro⟩, step113966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67482 : Forces 14 118 12 [1,4,10,0,0,8,11,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67483 : Forces 14 118 12 [1,4,10,0,0,8,0,3,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67484 : Forces 14 118 12 [1,4,10,0,0,8,0,3,0,6,11,7,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35521 : Forces 14 118 11 [1,4,10,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step67479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67480⟩, step67481⟩, True.intro⟩, step67482⟩, True.intro⟩, step67483⟩, True.intro⟩, step67484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35522 : Forces 14 118 11 [1,4,0,10,0,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step67485 : Forces 14 118 12 [1,4,0,0,10,8,0,3,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113967 : Forces 14 118 13 [1,4,11,0,10,8,0,3,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113968 : Forces 14 118 13 [1,4,11,12,10,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step113969 : Forces 14 118 13 [1,4,11,0,10,8,12,3,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113970 : Forces 14 118 13 [1,4,11,0,10,8,0,3,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step113971 : Forces 14 118 13 [1,4,11,0,10,8,0,3,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step67486 : Forces 14 118 12 [1,4,11,0,10,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step113967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113968⟩, True.intro⟩, True.intro⟩, step113969⟩, True.intro⟩, step113970⟩, True.intro⟩, step113971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67487 : Forces 14 118 12 [1,4,0,11,10,8,0,3,0,6,0,7,2] [] Required := by
  refine priced 10004 [(469,p 0x366ad46cd4a0a94730939441c834618830c2),(469,p 0x1b356a2a52504c839841ca2c418820c2),(156,p 0xd9ab51529282241cc2c418820c2)] ?_
  decide +kernel

theorem step67488 : Forces 14 118 12 [1,4,0,0,10,8,11,3,0,6,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x366ad46cd4a05a4e292614929134618830c2),(991,p 0xd9ab515292812938d24418820c2),(90,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step67489 : Forces 14 118 12 [1,4,0,0,10,8,0,3,11,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step67490 : Forces 14 118 12 [1,4,0,0,10,8,0,3,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step35523 : Forces 14 118 11 [1,4,0,0,10,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step67485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67486⟩, step67487⟩, True.intro⟩, True.intro⟩, step67488⟩, True.intro⟩, step67489⟩, True.intro⟩, step67490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35524 : Forces 14 118 11 [1,4,0,0,0,8,10,3,0,6,0,7,2] [] Required := by
  refine priced 10001 [(227,p 0x6cd5a8b96940a49c524c44d2c418820c2),(228,p 0x6cd5a8a94940a49c4a4c44d2c418820c2),(227,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(909,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step35525 : Forces 14 118 11 [1,4,0,0,0,8,0,3,10,6,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682e51cc55134618830c2),(1,p 0x6cd5a86ad235682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step35526 : Forces 14 118 11 [1,4,0,0,0,8,0,3,0,6,10,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x172d282641cc44d24418820c2),(556,p 0x1529282241cc34d24418820c2)] ?_
  decide +kernel

theorem step18839 : Forces 14 118 10 [1,4,0,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step35520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35521⟩, step35522⟩, step35523⟩, True.intro⟩, step35524⟩, True.intro⟩, step35525⟩, True.intro⟩, step35526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9729 : Forces 14 118 9 [1,4,0,0,0,8,0,3,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18839
  decide +kernel

theorem step9730 : Forces 14 118 9 [1,4,0,0,0,0,8,3,0,6,0,7,2] [] Required := by
  refine priced 10004 [(110,p 0xd9ab51b35281693954512c518828c2),(220,p 0xd9ab5172d2814939144d2c418820c2),(879,p 0xd9ab515292814939144d2c418820c2),(220,p 0xd9ab51529281493913cb24418820c2),(219,p 0xb5ac294a)] ?_
  decide +kernel

theorem step9731 : Forces 14 118 9 [1,4,0,0,0,0,0,3,8,6,0,7,2] [] Required := by
  refine priced 23 [(1,p 0xd9ab50d5a46ad05d54cf34518828c2),(1,p 0xd9ab50d5a45ad055344f34518828c2)] ?_
  decide +kernel

theorem step9732 : Forces 14 118 9 [1,4,0,0,0,0,0,3,0,6,8,7,2] [] Required := by
  refine priced 10003 [(323,p 0x366a5055144d2c518828c2),(967,p 0x2a52504d13cd24418820c2),(323,p 0x2a525044f34b24318818c2),(322,p 0x226962108),(968,p 0x294a)] ?_
  decide +kernel

theorem step4108 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step9725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9726⟩, step9727⟩, step9728⟩, step9729⟩, step9730⟩, True.intro⟩, step9731⟩, True.intro⟩, step9732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4109 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb65a5055344f34518828c2),(2,p 0x6cd62cdaa52504d13cd24418820c2),(2,p 0x6cd62caa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4110 : Forces 14 118 8 [1,4,7,0,0,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 9998 [(833,p 0x366b166d72d282a9a268a41852082902),(1250,p 0xd9ac5974c94a089a6922106)] ?_
  decide +kernel

theorem step9733 : Forces 14 118 9 [1,4,0,7,0,0,0,3,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a9a2394834518828c2),(2,p 0x366b166d529282689e314824418820c2),(2,p 0xd9ac5954c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9734 : Forces 14 118 9 [1,4,8,7,0,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36d9694154d11ca40c51852882942),(62,p 0x1b358b36b9494134511ca40a51852882942),(27,p 0x1b358b36b94941344f18a40a51852882942),(418,p 0x366b166d729282689e3148),(27,p 0x366b166d725282679e3148),(10,p 0x366b1665325282279a3148),(99,p 0x366b165d325282279a2948),(275,p 0xd9ac5954c94a089e314a),(89,p 0xd9ac5954c94a089a314a),(10,p 0x366b165494a489a294a),(179,p 0xd9ac5894a479a294a)] ?_
  decide +kernel

theorem step9735 : Forces 14 118 9 [1,4,0,7,8,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10003 [(171,p 0x1b358b36d9a94174c9314498834618830c2),(171,p 0x1b358b36d9694154c9314418834518828c2),(85,p 0x1b358b36d9694154c8314398834518828c2),(171,p 0x1b358b36c9694154c831439882c518828c2),(428,p 0x1b358b36b94941344831431882c518828c2)] ?_
  decide +kernel

theorem step18840 : Forces 14 118 10 [1,4,0,7,0,8,0,3,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18841 : Forces 14 118 10 [1,4,9,7,0,8,0,3,0,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step18842 : Forces 14 118 10 [1,4,0,7,9,8,0,3,0,0,6,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b6cb4a0a92730839441c834618830c2),(577,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(193,p 0xd9ac59b5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step18843 : Forces 14 118 10 [1,4,0,7,0,8,9,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ac59b5cb4a04a4e252622394824418820c2),(185,p 0x6cd62cdaa5250252722394824418820c2),(370,p 0x6cd62cdaa525025271e314824418820c2),(185,p 0x6cd62cba64a5025271e314824418820c2),(371,p 0xd9ac5954c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step18844 : Forces 14 118 10 [1,4,0,7,0,8,0,3,9,0,6,0,2] [] Required := by
  refine priced 10002 [(348,p 0xd9ac59b354918a41524e626414834618830c2),(75,p 0xd9ac59b354916a41324e622394834618830c2),(522,p 0xd9ac59b2d4916a41324e61e314824418820c2),(299,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step18845 : Forces 14 118 10 [1,4,0,7,0,8,0,3,0,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35527 : Forces 14 118 11 [1,4,0,7,0,8,0,3,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35528 : Forces 14 118 11 [1,4,10,7,0,8,0,3,0,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step35529 : Forces 14 118 11 [1,4,0,7,10,8,0,3,0,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step35530 : Forces 14 118 11 [1,4,0,7,0,8,10,3,0,0,6,9,2] [] Required := by
  refine priced 10001 [(85,p 0x1b5ca4a04a4e25262241482c518828c2),(599,p 0x1b5ca4a04a4e252622394824418820c2),(85,p 0x1b54a4a04a4e252622394824418820c2),(428,p 0x1b54a4a04a4e25261e314824418820c2),(427,p 0xcaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step35531 : Forces 14 118 11 [1,4,0,7,0,8,0,3,10,0,6,9,2] [] Required := by
  refine priced 10004 [(463,p 0x1b35491aa41528e626414834618830c2),(93,p 0x1b314916a41524e61e314824418820c2),(648,p 0x17294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step35532 : Forces 14 118 11 [1,4,0,7,0,8,0,3,0,10,6,9,2] [] Required := by
  refine priced 10002 [(1111,p 0xb96941320e622314824418820c2),(556,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step18846 : Forces 14 118 10 [1,4,0,7,0,8,0,3,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step35527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35528⟩, True.intro⟩, step35529⟩, True.intro⟩, step35530⟩, True.intro⟩, step35531⟩, step35532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9736 : Forces 14 118 9 [1,4,0,7,0,8,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step18840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18841⟩, True.intro⟩, step18842⟩, True.intro⟩, step18843⟩, True.intro⟩, step18844⟩, step18845⟩, True.intro⟩, step18846⟩, True.intro⟩
  decide +kernel

theorem step9737 : Forces 14 118 9 [1,4,0,7,0,0,8,3,0,0,6,0,2] [] Required := by
  refine priced 10001 [(111,p 0x1b358b36d98940b49c9a241482c518828c2),(556,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step9738 : Forces 14 118 9 [1,4,0,7,0,0,0,3,8,0,6,0,2] [] Required := by
  refine priced 10002 [(192,p 0x1b358b366a9235482e9a6414834618830c2),(193,p 0x1b358b366a9235482a9a6414834618830c2),(192,p 0x1b358b366a9235482a9a6414834518828c2),(577,p 0x1b358b2e529229482689a294824418820c2)] ?_
  decide +kernel

theorem step9739 : Forces 14 118 9 [1,4,0,7,0,0,0,3,0,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b2d282a9a2394834518828c2),(1,p 0x1b358b1ac51529282689e314824418820c2)] ?_
  decide +kernel

theorem step18847 : Forces 14 118 10 [1,4,0,7,0,0,0,3,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step18848 : Forces 14 118 10 [1,4,9,7,0,0,0,3,0,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step18849 : Forces 14 118 10 [1,4,0,7,9,0,0,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step67491 : Forces 14 118 12 [1,4,0,7,0,9,0,3,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67492 : Forces 14 118 12 [1,4,11,7,0,9,0,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step67493 : Forces 14 118 12 [1,4,0,7,11,9,0,3,0,0,6,8,2] [] Required := by
  refine priced 21 [(1,p 0x1b6cd4a0a92730839441c834618830c2),(1,p 0x1b5cb4a0992730839441c82c518828c2)] ?_
  decide +kernel

theorem step67494 : Forces 14 118 12 [1,4,0,7,0,9,11,3,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step67495 : Forces 14 118 12 [1,4,0,7,0,9,0,3,11,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step67496 : Forces 14 118 12 [1,4,0,7,0,9,0,3,0,11,6,8,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a941728e626414834618830c2),(588,p 0xa94941320e61e314824418820c2),(589,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step35533 : Forces 14 118 11 [1,4,0,7,0,9,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67492⟩, True.intro⟩, step67493⟩, True.intro⟩, step67494⟩, True.intro⟩, step67495⟩, step67496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18850 : Forces 14 118 10 [1,4,0,7,0,9,0,3,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step35533
  decide +kernel

theorem step67497 : Forces 14 118 12 [1,4,0,7,0,0,9,3,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67498 : Forces 14 118 12 [1,4,11,7,0,0,9,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step150825 : Forces 14 118 14 [1,4,0,7,11,0,9,3,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150826 : Forces 14 118 14 [1,4,13,7,11,0,9,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step150827 : Forces 14 118 14 [1,4,0,7,11,13,9,3,0,0,6,8,2] [] Required := by
  refine priced 10003 [(526,p 0x36d96940a49c4a4c34518828c2),(527,p 0x36b96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step150828 : Forces 14 118 14 [1,4,0,7,11,0,9,3,13,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step150829 : Forces 14 118 14 [1,4,0,7,11,0,9,3,0,13,6,8,2] [] Required := by
  refine priced 40 [(1,p 0x6cd4a05a4e4c831441882c518828c2),(1,p 0x5ca4a04a4e44731431882c418820c2),(4,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step113972 : Forces 14 118 13 [1,4,0,7,11,0,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step150825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150826⟩, True.intro⟩, True.intro⟩, step150827⟩, True.intro⟩, True.intro⟩, step150828⟩, step150829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67499 : Forces 14 118 12 [1,4,0,7,11,0,9,3,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step113972
  decide +kernel

theorem step150830 : Forces 14 118 14 [1,4,0,7,0,11,9,3,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step150831 : Forces 14 118 14 [1,4,13,7,0,11,9,3,0,0,6,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step150832 : Forces 14 118 14 [1,4,0,7,13,11,9,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step150833 : Forces 14 118 14 [1,4,0,7,0,11,9,3,13,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step150834 : Forces 14 118 14 [1,4,0,7,0,11,9,3,0,13,6,8,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd4a0624e29262641482c518828c2),(1404,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step113973 : Forces 14 118 13 [1,4,0,7,0,11,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step150830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150831⟩, True.intro⟩, step150832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150833⟩, step150834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67500 : Forces 14 118 12 [1,4,0,7,0,11,9,3,0,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step113973
  decide +kernel

theorem step67501 : Forces 14 118 12 [1,4,0,7,0,0,9,3,11,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step67502 : Forces 14 118 12 [1,4,0,7,0,0,9,3,0,11,6,8,2] [] Required := by
  refine priced 10001 [(667,p 0xd96940a49c9a241482c518828c2),(666,p 0xa92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step35534 : Forces 14 118 11 [1,4,0,7,0,0,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step67497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67498⟩, True.intro⟩, step67499⟩, step67500⟩, True.intro⟩, True.intro⟩, step67501⟩, step67502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18851 : Forces 14 118 10 [1,4,0,7,0,0,9,3,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step35534
  decide +kernel

theorem step67503 : Forces 14 118 12 [1,4,0,7,0,0,0,3,9,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step67504 : Forces 14 118 12 [1,4,11,7,0,0,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step67505 : Forces 14 118 12 [1,4,0,7,11,0,0,3,9,0,6,8,2] [] Required := by
  refine priced 9996 [(526,p 0x1b35491aa4154c9314418834618830c2),(263,p 0x1b2d4916a41344731431882c518828c2),(88,p 0x294a22318c24318818c2),(965,p 0x529444631818c6)] ?_
  decide +kernel

theorem step150835 : Forces 14 118 14 [1,4,0,7,0,11,0,3,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150836 : Forces 14 118 14 [1,4,13,7,0,11,0,3,9,0,6,8,2] [] Required := by
  refine priced 2 [(1,p 0x5a9420e7162948)] ?_
  decide +kernel

theorem step150837 : Forces 14 118 14 [1,4,0,7,13,11,0,3,9,0,6,8,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step150838 : Forces 14 118 14 [1,4,0,7,0,11,13,3,9,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step150839 : Forces 14 118 14 [1,4,0,7,0,11,0,3,9,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step113974 : Forces 14 118 13 [1,4,0,7,0,11,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step150835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150836⟩, True.intro⟩, step150837⟩, True.intro⟩, step150838⟩, True.intro⟩, True.intro⟩, step150839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67506 : Forces 14 118 12 [1,4,0,7,0,11,0,3,9,0,6,8,2] [] Required := by
  refine advance 7 9 ?_ step113974
  decide +kernel

theorem step67507 : Forces 14 118 12 [1,4,0,7,0,0,11,3,9,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step67508 : Forces 14 118 12 [1,4,0,7,0,0,0,3,9,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step35535 : Forces 14 118 11 [1,4,0,7,0,0,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step67503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67504⟩, True.intro⟩, step67505⟩, step67506⟩, step67507⟩, True.intro⟩, True.intro⟩, step67508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18852 : Forces 14 118 10 [1,4,0,7,0,0,0,3,9,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step35535
  decide +kernel

theorem step18853 : Forces 14 118 10 [1,4,0,7,0,0,0,3,0,9,6,8,2] [] Required := by
  refine priced 16 [(1,p 0x1b2d282a9a2414834518828c2),(1,p 0x1529282689a314824418820c2)] ?_
  decide +kernel

theorem step9740 : Forces 14 118 9 [1,4,0,7,0,0,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step18847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18848⟩, True.intro⟩, step18849⟩, step18850⟩, step18851⟩, True.intro⟩, step18852⟩, step18853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4111 : Forces 14 118 8 [1,4,0,7,0,0,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step9733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9734⟩, True.intro⟩, step9735⟩, step9736⟩, step9737⟩, True.intro⟩, step9738⟩, step9739⟩, True.intro⟩, step9740⟩, True.intro⟩
  decide +kernel

end Pure14L118

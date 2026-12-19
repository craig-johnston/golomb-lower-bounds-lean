import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7658 : Forces 14 118 9 [1,3,0,0,0,0,0,5,0,6,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step7659 : Forces 14 118 9 [1,3,8,0,0,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0xd9ab51729282689e68a41852082902),(1053,p 0xd9ab51529282689a58841842082102),(1579,p 0x94a479a294a),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step29333 : Forces 14 118 11 [1,3,0,8,0,0,0,5,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step29334 : Forces 14 118 11 [1,3,10,8,0,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step29335 : Forces 14 118 11 [1,3,0,8,10,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 80 [(1,p 0x6cd5a8d9a9415548314418834618830c2),(2,p 0x6cd5a8d9694154c8314418834518828c2),(4,p 0x6cd5a8c96941544831439882c518828c2),(2,p 0x6cd5a8a949411447314318824418820c2)] ?_
  decide +kernel

theorem step29336 : Forces 14 118 11 [1,3,0,8,0,10,0,5,0,6,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step54047 : Forces 14 118 12 [1,3,0,8,0,0,10,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54048 : Forces 14 118 12 [1,3,11,8,0,0,10,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step54049 : Forces 14 118 12 [1,3,0,8,11,0,10,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad46cb4a0524e4c831441882c518828c2),(416,p 0x366ad45cb4a0524e44831439882c518828c2),(417,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step93792 : Forces 14 118 13 [1,3,0,8,0,11,10,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93793 : Forces 14 118 13 [1,3,12,8,0,11,10,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93794 : Forces 14 118 13 [1,3,0,8,12,11,10,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8c96940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step93795 : Forces 14 118 13 [1,3,0,8,0,11,10,5,12,6,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step93796 : Forces 14 118 13 [1,3,0,8,0,11,10,5,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step54050 : Forces 14 118 12 [1,3,0,8,0,11,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93793⟩, True.intro⟩, step93794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93795⟩, True.intro⟩, step93796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54051 : Forces 14 118 12 [1,3,0,8,0,0,10,5,11,6,0,7,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step54052 : Forces 14 118 12 [1,3,0,8,0,0,10,5,0,6,11,7,2] [] Required := by
  refine priced 10002 [(392,p 0xd96940a49c9a241482c518828c2),(196,p 0xc96940a49c8a239482c518828c2),(687,p 0xa94940949c89e314824418820c2),(98,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step29337 : Forces 14 118 11 [1,3,0,8,0,0,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54048⟩, True.intro⟩, step54049⟩, step54050⟩, True.intro⟩, True.intro⟩, step54051⟩, True.intro⟩, step54052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29338 : Forces 14 118 11 [1,3,0,8,0,0,0,5,10,6,0,7,2] [] Required := by
  refine priced 10002 [(300,p 0x6cd5a86ad235682eaa6414834618830c2),(86,p 0x6cd5a86ad235682aaa2414834618830c2),(129,p 0x6cd5a86ad235682a9a2394834518828c2),(86,p 0x6cd5a86ad22d682a9a2394834518828c2),(129,p 0x6cd5a86ad22d682a99a31482c518828c2),(343,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step29339 : Forces 14 118 11 [1,3,0,8,0,0,0,5,0,6,10,7,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step15769 : Forces 14 118 10 [1,3,0,8,0,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step29333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29334⟩, True.intro⟩, step29335⟩, step29336⟩, step29337⟩, True.intro⟩, step29338⟩, True.intro⟩, step29339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7660 : Forces 14 118 9 [1,3,0,8,0,0,0,5,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15769
  decide +kernel

theorem step29340 : Forces 14 118 11 [1,3,0,0,8,0,0,5,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54053 : Forces 14 118 12 [1,3,10,0,8,0,0,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step54054 : Forces 14 118 12 [1,3,10,11,8,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step93797 : Forces 14 118 13 [1,3,10,0,8,11,0,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93798 : Forces 14 118 13 [1,3,10,12,8,11,0,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174566 : Forces 14 118 16 [1,3,10,0,8,11,12,5,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174567 : Forces 14 118 16 [1,3,10,15,8,11,12,5,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step181293 : Forces 14 118 17 [1,3,10,0,8,11,12,5,15,6,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181294 : Forces 14 118 17 [1,3,10,16,8,11,12,5,15,6,0,7,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step181295 : Forces 14 118 17 [1,3,10,0,8,11,12,5,15,6,16,7,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step174568 : Forces 14 118 16 [1,3,10,0,8,11,12,5,15,6,0,7,2] [] Required := by
  refine splitGap ?_ step181293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174569 : Forces 14 118 16 [1,3,10,0,8,11,12,5,0,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step162956 : Forces 14 118 15 [1,3,10,0,8,11,12,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step174566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174568⟩, True.intro⟩, step174569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136522 : Forces 14 118 14 [1,3,10,0,8,11,12,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162956
  decide +kernel

theorem step93799 : Forces 14 118 13 [1,3,10,0,8,11,12,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step136522
  decide +kernel

theorem step93800 : Forces 14 118 13 [1,3,10,0,8,11,0,5,12,6,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x365ad44483982108)] ?_
  decide +kernel

theorem step93801 : Forces 14 118 13 [1,3,10,0,8,11,0,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step54055 : Forces 14 118 12 [1,3,10,0,8,11,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93798⟩, True.intro⟩, True.intro⟩, step93799⟩, True.intro⟩, step93800⟩, True.intro⟩, step93801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93802 : Forces 14 118 13 [1,3,10,0,8,0,11,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step93803 : Forces 14 118 13 [1,3,10,12,8,0,11,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step174570 : Forces 14 118 16 [1,3,10,0,8,12,11,5,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174571 : Forces 14 118 16 [1,3,10,15,8,12,11,5,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step174572 : Forces 14 118 16 [1,3,10,0,8,12,11,5,15,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174573 : Forces 14 118 16 [1,3,10,0,8,12,11,5,0,6,15,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step162957 : Forces 14 118 15 [1,3,10,0,8,12,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step174570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174572⟩, True.intro⟩, step174573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136523 : Forces 14 118 14 [1,3,10,0,8,12,11,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162957
  decide +kernel

theorem step93804 : Forces 14 118 13 [1,3,10,0,8,12,11,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step136523
  decide +kernel

theorem step93805 : Forces 14 118 13 [1,3,10,0,8,0,11,5,12,6,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xd9ab50d5a45ad04c831468a41852082902),(741,p 0x6cd5a85ad24c831468a41852082902),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step93806 : Forces 14 118 13 [1,3,10,0,8,0,11,5,0,6,12,7,2] [] Required := by
  refine priced 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x264a503463142108),(1,p 0x318c)] ?_
  decide +kernel

theorem step54056 : Forces 14 118 12 [1,3,10,0,8,0,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93803⟩, True.intro⟩, step93804⟩, True.intro⟩, True.intro⟩, step93805⟩, True.intro⟩, step93806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54057 : Forces 14 118 12 [1,3,10,0,8,0,0,5,11,6,0,7,2] [] Required := by
  refine priced 10001 [(291,p 0x366ad435691ab41554931478c41862083102),(97,p 0x366ad4356918b4154c931468c41852082902),(292,p 0x366ad4356916b4154c931468a41852082902),(97,p 0x366ad4356916b4154c831468a41852082902),(194,p 0x366ad42d6916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step54058 : Forces 14 118 12 [1,3,10,0,8,0,0,5,0,6,11,7,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step29341 : Forces 14 118 11 [1,3,10,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54054⟩, True.intro⟩, step54055⟩, step54056⟩, True.intro⟩, step54057⟩, True.intro⟩, step54058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54059 : Forces 14 118 12 [1,3,0,10,8,0,0,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54060 : Forces 14 118 12 [1,3,11,10,8,0,0,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step93807 : Forces 14 118 13 [1,3,0,10,8,11,0,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93808 : Forces 14 118 13 [1,3,12,10,8,11,0,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step93809 : Forces 14 118 13 [1,3,0,10,8,11,12,5,0,6,0,7,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step93810 : Forces 14 118 13 [1,3,0,10,8,11,0,5,12,6,0,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step93811 : Forces 14 118 13 [1,3,0,10,8,11,0,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step54061 : Forces 14 118 12 [1,3,0,10,8,11,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93809⟩, True.intro⟩, step93810⟩, True.intro⟩, step93811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54062 : Forces 14 118 12 [1,3,0,10,8,0,11,5,0,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step54063 : Forces 14 118 12 [1,3,0,10,8,0,0,5,11,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step54064 : Forces 14 118 12 [1,3,0,10,8,0,0,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step29342 : Forces 14 118 11 [1,3,0,10,8,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54060⟩, True.intro⟩, True.intro⟩, step54061⟩, step54062⟩, True.intro⟩, step54063⟩, True.intro⟩, step54064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54065 : Forces 14 118 12 [1,3,0,0,8,10,0,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93812 : Forces 14 118 13 [1,3,11,0,8,10,0,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93813 : Forces 14 118 13 [1,3,11,12,8,10,0,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136524 : Forces 14 118 14 [1,3,11,0,8,10,12,5,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136525 : Forces 14 118 14 [1,3,11,13,8,10,12,5,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step136526 : Forces 14 118 14 [1,3,11,0,8,10,12,5,13,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step136527 : Forces 14 118 14 [1,3,11,0,8,10,12,5,0,6,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step93814 : Forces 14 118 13 [1,3,11,0,8,10,12,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step136524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136526⟩, True.intro⟩, step136527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93815 : Forces 14 118 13 [1,3,11,0,8,10,0,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step93816 : Forces 14 118 13 [1,3,11,0,8,10,0,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step54066 : Forces 14 118 12 [1,3,11,0,8,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93813⟩, True.intro⟩, True.intro⟩, step93814⟩, True.intro⟩, step93815⟩, True.intro⟩, step93816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93817 : Forces 14 118 13 [1,3,0,11,8,10,0,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93818 : Forces 14 118 13 [1,3,12,11,8,10,0,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136528 : Forces 14 118 14 [1,3,0,11,8,10,12,5,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136529 : Forces 14 118 14 [1,3,13,11,8,10,12,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step136530 : Forces 14 118 14 [1,3,0,11,8,10,12,5,13,6,0,7,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step136531 : Forces 14 118 14 [1,3,0,11,8,10,12,5,0,6,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step93819 : Forces 14 118 13 [1,3,0,11,8,10,12,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step136528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136530⟩, True.intro⟩, step136531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93820 : Forces 14 118 13 [1,3,0,11,8,10,0,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step93821 : Forces 14 118 13 [1,3,0,11,8,10,0,5,0,6,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step54067 : Forces 14 118 12 [1,3,0,11,8,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93819⟩, True.intro⟩, step93820⟩, True.intro⟩, step93821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93822 : Forces 14 118 13 [1,3,0,0,8,10,11,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93823 : Forces 14 118 13 [1,3,12,0,8,10,11,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93824 : Forces 14 118 13 [1,3,0,12,8,10,11,5,0,6,0,7,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step93825 : Forces 14 118 13 [1,3,0,0,8,10,11,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step93826 : Forces 14 118 13 [1,3,0,0,8,10,11,5,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step54068 : Forces 14 118 12 [1,3,0,0,8,10,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93823⟩, step93824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93825⟩, True.intro⟩, step93826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54069 : Forces 14 118 12 [1,3,0,0,8,10,0,5,11,6,0,7,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step54070 : Forces 14 118 12 [1,3,0,0,8,10,0,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step29343 : Forces 14 118 11 [1,3,0,0,8,10,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54066⟩, step54067⟩, True.intro⟩, True.intro⟩, step54068⟩, True.intro⟩, step54069⟩, True.intro⟩, step54070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54071 : Forces 14 118 12 [1,3,0,0,8,0,10,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54072 : Forces 14 118 12 [1,3,11,0,8,0,10,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step54073 : Forces 14 118 12 [1,3,0,11,8,0,10,5,0,6,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step93827 : Forces 14 118 13 [1,3,0,0,8,11,10,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93828 : Forces 14 118 13 [1,3,12,0,8,11,10,5,0,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93829 : Forces 14 118 13 [1,3,0,12,8,11,10,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(290,p 0xd9ab51b352816938a4984a4a34618830c2),(145,p 0x366ad45ca4a0524e2c518828c2),(869,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step93830 : Forces 14 118 13 [1,3,0,0,8,11,10,5,12,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step93831 : Forces 14 118 13 [1,3,0,0,8,11,10,5,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step54074 : Forces 14 118 12 [1,3,0,0,8,11,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93828⟩, step93829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93830⟩, True.intro⟩, step93831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54075 : Forces 14 118 12 [1,3,0,0,8,0,10,5,11,6,0,7,2] [] Required := by
  refine priced 10000 [(385,p 0x1b356a1ab48b5a0a92628f2c518828c2),(128,p 0x1b356a1ab48b5a0990628f2c518828c2),(256,p 0xd9ab50b5a4990628d2c518828c2),(513,p 0x6cd5a888e628b24418820c2)] ?_
  decide +kernel

theorem step93832 : Forces 14 118 13 [1,3,0,0,8,0,10,5,0,6,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93833 : Forces 14 118 13 [1,3,12,0,8,0,10,5,0,6,11,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93834 : Forces 14 118 13 [1,3,0,12,8,0,10,5,0,6,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step93835 : Forces 14 118 13 [1,3,0,0,8,12,10,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step93836 : Forces 14 118 13 [1,3,0,0,8,0,10,5,12,6,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step54076 : Forces 14 118 12 [1,3,0,0,8,0,10,5,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step93832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93833⟩, step93834⟩, True.intro⟩, step93835⟩, True.intro⟩, True.intro⟩, step93836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29344 : Forces 14 118 11 [1,3,0,0,8,0,10,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54072⟩, step54073⟩, True.intro⟩, step54074⟩, True.intro⟩, True.intro⟩, step54075⟩, True.intro⟩, step54076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29345 : Forces 14 118 11 [1,3,0,0,8,0,0,5,10,6,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a86ad235682aa92628f34618830c2),(454,p 0x6cd5a86ad22d682a990628d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step54077 : Forces 14 118 12 [1,3,0,0,8,0,0,5,0,6,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step54078 : Forces 14 118 12 [1,3,11,0,8,0,0,5,0,6,10,7,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step54079 : Forces 14 118 12 [1,3,0,11,8,0,0,5,0,6,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step54080 : Forces 14 118 12 [1,3,0,0,8,11,0,5,0,6,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step54081 : Forces 14 118 12 [1,3,0,0,8,0,11,5,0,6,10,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step54082 : Forces 14 118 12 [1,3,0,0,8,0,0,5,11,6,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step29346 : Forces 14 118 11 [1,3,0,0,8,0,0,5,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step54077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54078⟩, step54079⟩, True.intro⟩, step54080⟩, step54081⟩, True.intro⟩, step54082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15770 : Forces 14 118 10 [1,3,0,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step29340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29341⟩, step29342⟩, True.intro⟩, step29343⟩, step29344⟩, True.intro⟩, step29345⟩, True.intro⟩, step29346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7661 : Forces 14 118 9 [1,3,0,0,8,0,0,5,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15770
  decide +kernel

theorem step29347 : Forces 14 118 11 [1,3,0,0,0,8,0,5,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step54083 : Forces 14 118 12 [1,3,10,0,0,8,0,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step54084 : Forces 14 118 12 [1,3,10,11,0,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step93837 : Forces 14 118 13 [1,3,10,0,11,8,0,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93838 : Forces 14 118 13 [1,3,10,12,11,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174574 : Forces 14 118 16 [1,3,10,0,11,8,12,5,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174575 : Forces 14 118 16 [1,3,10,15,11,8,12,5,0,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step174576 : Forces 14 118 16 [1,3,10,0,11,8,12,5,15,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174577 : Forces 14 118 16 [1,3,10,0,11,8,12,5,0,6,15,7,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c58841842082102)] ?_
  decide +kernel

theorem step162958 : Forces 14 118 15 [1,3,10,0,11,8,12,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step174574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174576⟩, True.intro⟩, step174577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136532 : Forces 14 118 14 [1,3,10,0,11,8,12,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162958
  decide +kernel

theorem step93839 : Forces 14 118 13 [1,3,10,0,11,8,12,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step136532
  decide +kernel

theorem step93840 : Forces 14 118 13 [1,3,10,0,11,8,0,5,12,6,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x365ad44483982108)] ?_
  decide +kernel

theorem step93841 : Forces 14 118 13 [1,3,10,0,11,8,0,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step54085 : Forces 14 118 12 [1,3,10,0,11,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93838⟩, True.intro⟩, True.intro⟩, step93839⟩, True.intro⟩, step93840⟩, True.intro⟩, step93841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93842 : Forces 14 118 13 [1,3,10,0,0,8,11,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step93843 : Forces 14 118 13 [1,3,10,12,0,8,11,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step174578 : Forces 14 118 16 [1,3,10,0,12,8,11,5,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174579 : Forces 14 118 16 [1,3,10,15,12,8,11,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step174580 : Forces 14 118 16 [1,3,10,0,12,8,11,5,15,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174581 : Forces 14 118 16 [1,3,10,0,12,8,11,5,0,6,15,7,2] [] Required := by
  refine collision 5 8 10 13 24 ?_
  decide +kernel

theorem step162959 : Forces 14 118 15 [1,3,10,0,12,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step174578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174580⟩, True.intro⟩, step174581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136533 : Forces 14 118 14 [1,3,10,0,12,8,11,5,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162959
  decide +kernel

theorem step93844 : Forces 14 118 13 [1,3,10,0,12,8,11,5,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step136533
  decide +kernel

theorem step93845 : Forces 14 118 13 [1,3,10,0,0,8,11,5,12,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step93846 : Forces 14 118 13 [1,3,10,0,0,8,11,5,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step54086 : Forces 14 118 12 [1,3,10,0,0,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93843⟩, step93844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93845⟩, True.intro⟩, step93846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54087 : Forces 14 118 12 [1,3,10,0,0,8,0,5,11,6,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x366ad435691ab41528e62678c41862083102),(1,p 0xd98b51320e61a58841842082102),(1,p 0x365ad44483986922106)] ?_
  decide +kernel

theorem step54088 : Forces 14 118 12 [1,3,10,0,0,8,0,5,0,6,11,7,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29348 : Forces 14 118 11 [1,3,10,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54084⟩, step54085⟩, True.intro⟩, step54086⟩, True.intro⟩, step54087⟩, True.intro⟩, step54088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29349 : Forces 14 118 11 [1,3,0,10,0,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step54089 : Forces 14 118 12 [1,3,0,0,10,8,0,5,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93847 : Forces 14 118 13 [1,3,11,0,10,8,0,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93848 : Forces 14 118 13 [1,3,11,12,10,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step136534 : Forces 14 118 14 [1,3,11,0,10,8,12,5,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136535 : Forces 14 118 14 [1,3,11,13,10,8,12,5,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step136536 : Forces 14 118 14 [1,3,11,0,10,8,12,5,13,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step136537 : Forces 14 118 14 [1,3,11,0,10,8,12,5,0,6,13,7,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step93849 : Forces 14 118 13 [1,3,11,0,10,8,12,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step136534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136536⟩, True.intro⟩, step136537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93850 : Forces 14 118 13 [1,3,11,0,10,8,0,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step93851 : Forces 14 118 13 [1,3,11,0,10,8,0,5,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step54090 : Forces 14 118 12 [1,3,11,0,10,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93848⟩, True.intro⟩, True.intro⟩, step93849⟩, True.intro⟩, step93850⟩, True.intro⟩, step93851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54091 : Forces 14 118 12 [1,3,0,11,10,8,0,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step93852 : Forces 14 118 13 [1,3,0,0,10,8,11,5,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step93853 : Forces 14 118 13 [1,3,12,0,10,8,11,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93854 : Forces 14 118 13 [1,3,0,12,10,8,11,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(290,p 0xd9ab51b352816938a4984a4a34618830c2),(145,p 0x366ad45ca4a0524e2c518828c2),(869,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step93855 : Forces 14 118 13 [1,3,0,0,10,8,11,5,12,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step93856 : Forces 14 118 13 [1,3,0,0,10,8,11,5,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step54092 : Forces 14 118 12 [1,3,0,0,10,8,11,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step93852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93853⟩, step93854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93855⟩, True.intro⟩, step93856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54093 : Forces 14 118 12 [1,3,0,0,10,8,0,5,11,6,0,7,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step54094 : Forces 14 118 12 [1,3,0,0,10,8,0,5,0,6,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step29350 : Forces 14 118 11 [1,3,0,0,10,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step54089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54090⟩, step54091⟩, True.intro⟩, True.intro⟩, step54092⟩, True.intro⟩, step54093⟩, True.intro⟩, step54094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29351 : Forces 14 118 11 [1,3,0,0,0,8,10,5,0,6,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step29352 : Forces 14 118 11 [1,3,0,0,0,8,0,5,10,6,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step29353 : Forces 14 118 11 [1,3,0,0,0,8,0,5,0,6,10,7,2] [] Required := by
  refine priced 9998 [(161,p 0x1b35282e51cc4d134618830c2),(968,p 0x1729282241cc3cd24418820c2),(323,p 0x1529282241cc3cd24318818c2),(322,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step15771 : Forces 14 118 10 [1,3,0,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step29347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29348⟩, step29349⟩, step29350⟩, True.intro⟩, step29351⟩, True.intro⟩, step29352⟩, True.intro⟩, step29353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7662 : Forces 14 118 9 [1,3,0,0,0,8,0,5,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15771
  decide +kernel

theorem step7663 : Forces 14 118 9 [1,3,0,0,0,0,8,5,0,6,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step7664 : Forces 14 118 9 [1,3,0,0,0,0,0,5,8,6,0,7,2] [] Required := by
  refine priced 10000 [(444,p 0xd9ab50d5a46ad05d54d134618830c2),(167,p 0xd9ab50d5a46ad055544d2c518828c2),(56,p 0xd9ab50c5a45ad055544d2c518828c2),(166,p 0xd9ab50c5a45ad055334d2c518828c2),(56,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step7665 : Forces 14 118 9 [1,3,0,0,0,0,0,5,0,6,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step3272 : Forces 14 118 8 [1,3,0,0,0,0,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step7658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7659⟩, step7660⟩, step7661⟩, step7662⟩, step7663⟩, True.intro⟩, step7664⟩, True.intro⟩, step7665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3273 : Forces 14 118 8 [1,3,0,0,0,0,0,5,0,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb65a5055344f34518828c2),(2,p 0x6cd62cdaa52504d13cd24418820c2),(2,p 0x6cd62caa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3274 : Forces 14 118 8 [1,3,7,0,0,0,0,5,0,0,6,0,2] [] Required := by
  refine priced 10001 [(783,p 0x366b166d72d28269a268a41852082902),(40,p 0x366b166d72d282689e68841842082102),(101,p 0x366b166d72d282689a58841842082102),(40,p 0x366b166d529282689a58841842082102),(20,p 0x366b166d525282689a58841842082102),(201,p 0x366b165d525282689a58841842082102),(20,p 0x366b165d525282289a58841842082102),(803,p 0x366b165d325282269a2108)] ?_
  decide +kernel

end Pure14L118

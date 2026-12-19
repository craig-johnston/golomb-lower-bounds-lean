import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8741 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41c520c4cf34618830c2),(4,p 0x3efb662925ca41c4a0c44f34518828c2),(4,p 0x3ecae5a9254941c420c3cb24418820c2),(2,p 0x195ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step8742 : Forces 16 158 12 [1,3,11,0,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8743 : Forces 16 158 12 [1,3,0,11,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7df3d492e5a0e2d062641483c718838c2),(2,p 0x1f6d72d492a4a0e21061e314824418820c2),(1,p 0x1f6572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14502 : Forces 16 158 13 [1,3,0,0,11,9,10,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7df31492e5a0e290612828f34618830c2),(4,p 0x1f7db31492e520e250610828f34518828c2),(4,p 0xfb2b96a495250710830b24418820c2),(2,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14503 : Forces 16 158 13 [1,3,12,0,11,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14504 : Forces 16 158 13 [1,3,0,12,11,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(169,p 0xfbef9aa4972d0714830941442083c718838c2),(170,p 0x7df7cc524b96838a4184a0a34618830c2),(339,p 0x7df6cc524b948389418420a34518828c2),(339,p 0x3ecae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step14505 : Forces 16 158 13 [1,3,0,0,11,9,10,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cc5245a902d4714a30f34618830c2),(4,p 0x3efb662922d4814a38f34518828c2),(4,p 0x1f6572d4914a40b24418820c2),(2,p 0x32b94a5091c318818c2)] ?_
  decide +kernel

theorem step14506 : Forces 16 158 13 [1,3,0,0,11,9,10,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step20741 : Forces 16 158 15 [1,3,0,0,11,9,10,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20742 : Forces 16 158 15 [1,3,14,0,11,9,10,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20743 : Forces 16 158 15 [1,3,0,14,11,9,10,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20744 : Forces 16 158 15 [1,3,0,0,11,9,10,14,6,0,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step20745 : Forces 16 158 15 [1,3,0,0,11,9,10,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step20746 : Forces 16 158 15 [1,3,0,0,11,9,10,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 10004 [(244,p 0x1f39492e5a0e290612828f34618830c2),(488,p 0x1931492e520e250610828f34518828c2),(244,p 0xb96a495250710830b24418820c2),(244,p 0x1529491284091c318818c2)] ?_
  decide +kernel

theorem step18775 : Forces 16 158 14 [1,3,0,0,11,9,10,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20742⟩, step20743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20744⟩, True.intro⟩, step20745⟩, True.intro⟩, step20746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14507 : Forces 16 158 13 [1,3,0,0,11,9,10,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18775
  decide +kernel

theorem step14508 : Forces 16 158 13 [1,3,0,0,11,9,10,0,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step8744 : Forces 16 158 12 [1,3,0,0,11,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14503⟩, step14504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14505⟩, True.intro⟩, step14506⟩, step14507⟩, step14508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8745 : Forces 16 158 12 [1,3,0,0,0,9,10,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7d95cb52452903cb24418820c2),(1666,p 0x657294a1a2108)] ?_
  decide +kernel

theorem step8746 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9997 [(33,p 0x1f7cf5a87ad264b41c5a0c5513c718838c2),(78,p 0x1f7cf5a87ad25cb41c520c4d13c718838c2),(34,p 0x1f7cf5a87ad25cb41c520c4d13c618830c2),(245,p 0x1f7cf5a87ad25cb41c520c4cf34618830c2),(691,p 0x1f64b5a85ad254941c420c3cd24418820c2),(268,p 0x195cb5a84a103491c318818c2)] ?_
  decide +kernel

theorem step14509 : Forces 16 158 13 [1,3,0,0,0,9,10,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14510 : Forces 16 158 13 [1,3,12,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14511 : Forces 16 158 13 [1,3,0,12,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0xf9ec59f3d492e5a0e2d062641483c718838c2),(2,p 0xf9ac5972d492a4a0e21061e314824418820c2),(1,p 0xf98c5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20747 : Forces 16 158 15 [1,3,0,0,12,9,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20748 : Forces 16 158 15 [1,3,14,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20749 : Forces 16 158 15 [1,3,0,14,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20750 : Forces 16 158 15 [1,3,0,0,12,9,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a38f2c518828c2),(477,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step20751 : Forces 16 158 15 [1,3,0,0,12,9,10,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step20752 : Forces 16 158 15 [1,3,0,0,12,9,10,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290612828f34618830c2),(4,p 0x1b31492e520e250610828f34518828c2),(4,p 0xb96a495250710830b24418820c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step18776 : Forces 16 158 14 [1,3,0,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20748⟩, step20749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20750⟩, True.intro⟩, step20751⟩, True.intro⟩, step20752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14512 : Forces 16 158 13 [1,3,0,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18776
  decide +kernel

theorem step14513 : Forces 16 158 13 [1,3,0,0,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14514 : Forces 16 158 13 [1,3,0,0,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14515 : Forces 16 158 13 [1,3,0,0,0,9,10,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8747 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step14509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14510⟩, step14511⟩, step14512⟩, True.intro⟩, True.intro⟩, step14513⟩, True.intro⟩, step14514⟩, True.intro⟩, step14515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8748 : Forces 16 158 12 [1,3,0,0,0,9,10,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step4015 : Forces 16 158 11 [1,3,0,0,0,9,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8742⟩, step8743⟩, step8744⟩, True.intro⟩, True.intro⟩, step8745⟩, True.intro⟩, step8746⟩, step8747⟩, step8748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8749 : Forces 16 158 12 [1,3,0,0,0,9,0,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62922d482e51cc4cf34618830c2),(4,p 0x3efb662922d482a49cc44f34518828c2),(4,p 0x3ecae5a9229482641cc3cb24418820c2),(2,p 0x195ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step8750 : Forces 16 158 12 [1,3,11,0,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8751 : Forces 16 158 12 [1,3,0,11,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f6d72d4914a41320e61e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step8752 : Forces 16 158 12 [1,3,0,0,11,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(177,p 0x1f7df354918a41728e612729134618830c2),(88,p 0x1f7db314916a41528e612728f34618830c2),(443,p 0x1f7db314916a41524e612728f34518828c2),(88,p 0x1f6d72d4914a41324e60e728d24418820c2),(89,p 0x1f6d72d4914a41320e60e728d24418820c2),(442,p 0x195d529490e73891c318818c2)] ?_
  decide +kernel

theorem step8753 : Forces 16 158 12 [1,3,0,0,0,9,11,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7d95cb52452903cb24418820c2),(1666,p 0x657294a1a2108)] ?_
  decide +kernel

theorem step8754 : Forces 16 158 12 [1,3,0,0,0,9,0,10,6,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b58739c59218c6)] ?_
  decide +kernel

theorem step14516 : Forces 16 158 13 [1,3,0,0,0,9,0,10,6,0,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step14517 : Forces 16 158 13 [1,3,12,0,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14518 : Forces 16 158 13 [1,3,0,12,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xf9ac5972d4914a41320e61e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step14519 : Forces 16 158 13 [1,3,0,0,12,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(233,p 0xf9ec59f354918a41728e612729134618830c2),(697,p 0xf9ec5992d4916a41524e610728d2c518828c2),(233,p 0x18c61529490e73891c318818c2),(232,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step14520 : Forces 16 158 13 [1,3,0,0,0,9,12,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14521 : Forces 16 158 13 [1,3,0,0,0,9,0,10,6,12,11,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step14522 : Forces 16 158 13 [1,3,0,0,0,9,0,10,6,0,11,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step8755 : Forces 16 158 12 [1,3,0,0,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step14516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14517⟩, step14518⟩, step14519⟩, True.intro⟩, step14520⟩, True.intro⟩, True.intro⟩, step14521⟩, True.intro⟩, step14522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8756 : Forces 16 158 12 [1,3,0,0,0,9,0,10,6,0,0,11,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0xfbe6a922d482e51cc44f34618830c2),(58,p 0xfba62922d482a49cc44f34518828c2),(174,p 0xfb662922d482a49cc44f34518828c2),(173,p 0xfb65a922d482a49cc44f2c518828c2),(405,p 0xdae5a9229482641cc3cd24418820c2),(404,p 0x5d729492239cc34b1c318818c2),(87,p 0x5ca52839ce2c91c318818c2),(144,p 0xb94a50739c59218c6)] ?_
  decide +kernel

theorem step4016 : Forces 16 158 11 [1,3,0,0,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8750⟩, step8751⟩, step8752⟩, True.intro⟩, step8753⟩, True.intro⟩, True.intro⟩, step8754⟩, step8755⟩, step8756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4017 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ef9eb50d5a4bae51cc4cf34618830c2),(513,p 0x3ec96b50b5a4aa641cc3cd24418820c2),(256,p 0x192d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8757 : Forces 16 158 12 [1,3,0,0,0,9,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8758 : Forces 16 158 12 [1,3,11,0,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step14523 : Forces 16 158 13 [1,3,0,11,0,9,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14524 : Forces 16 158 13 [1,3,12,11,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14525 : Forces 16 158 13 [1,3,0,11,12,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20753 : Forces 16 158 15 [1,3,0,11,0,9,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20754 : Forces 16 158 15 [1,3,14,11,0,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20755 : Forces 16 158 15 [1,3,0,11,14,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cf62cf9aa4972d0714830941442083c618830c2),(208,p 0x3e7b166cc524b948389418420a34618830c2),(208,p 0x3e7b1664b524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step20756 : Forces 16 158 15 [1,3,0,11,0,9,12,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24640 : Forces 16 158 17 [1,3,0,11,0,9,12,0,6,14,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24641 : Forces 16 158 17 [1,3,16,11,0,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step25759 : Forces 16 158 18 [1,3,0,11,16,9,12,0,6,14,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25760 : Forces 16 158 18 [1,3,17,11,16,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25761 : Forces 16 158 18 [1,3,0,11,16,9,12,17,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step25762 : Forces 16 158 18 [1,3,0,11,16,9,12,0,6,14,10,17,8,5,2] [] Required := by
  refine collision 8 11 11 14 30 ?_
  decide +kernel

theorem step24642 : Forces 16 158 17 [1,3,0,11,16,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25763 : Forces 16 158 18 [1,3,0,11,0,9,12,16,6,14,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25764 : Forces 16 158 18 [1,3,17,11,0,9,12,16,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25765 : Forces 16 158 18 [1,3,0,11,17,9,12,16,6,14,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step25766 : Forces 16 158 18 [1,3,0,11,0,9,12,16,6,14,10,17,8,5,2] [] Required := by
  refine collision 8 11 11 14 30 ?_
  decide +kernel

theorem step24643 : Forces 16 158 17 [1,3,0,11,0,9,12,16,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25764⟩, True.intro⟩, step25765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24644 : Forces 16 158 17 [1,3,0,11,0,9,12,0,6,14,10,16,8,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step22845 : Forces 16 158 16 [1,3,0,11,0,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24641⟩, True.intro⟩, step24642⟩, True.intro⟩, True.intro⟩, step24643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20757 : Forces 16 158 15 [1,3,0,11,0,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22845
  decide +kernel

theorem step20758 : Forces 16 158 15 [1,3,0,11,0,9,12,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18777 : Forces 16 158 14 [1,3,0,11,0,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20754⟩, True.intro⟩, step20755⟩, True.intro⟩, True.intro⟩, step20756⟩, True.intro⟩, step20757⟩, True.intro⟩, step20758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14526 : Forces 16 158 13 [1,3,0,11,0,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18777
  decide +kernel

theorem step20759 : Forces 16 158 15 [1,3,0,11,0,9,0,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step20760 : Forces 16 158 15 [1,3,14,11,0,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step20761 : Forces 16 158 15 [1,3,0,11,14,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step20762 : Forces 16 158 15 [1,3,0,11,0,9,14,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24645 : Forces 16 158 17 [1,3,0,11,0,9,0,12,6,14,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c49728e626394834618830c2),(4,p 0x3e7b16358a18c49524e622394834518828c2),(4,p 0xf98c59320e61e294824418820c2),(2,p 0x18c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step24646 : Forces 16 158 17 [1,3,16,11,0,9,0,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step25767 : Forces 16 158 18 [1,3,0,11,16,9,0,12,6,14,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b94730939439c834618830c2),(4,p 0x1f3d8b1ac50c624a92730839439c834518828c2),(4,p 0x3e63164c839839ca24418820c2),(2,p 0xc63039ce1c318818c2)] ?_
  decide +kernel

theorem step25768 : Forces 16 158 18 [1,3,17,11,16,9,0,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25769 : Forces 16 158 18 [1,3,0,11,16,9,17,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 7 7 11 42 ?_
  decide +kernel

theorem step25770 : Forces 16 158 18 [1,3,0,11,16,9,0,12,6,14,10,17,8,5,2] [] Required := by
  refine collision 7 10 11 15 32 ?_
  decide +kernel

theorem step24647 : Forces 16 158 17 [1,3,0,11,16,9,0,12,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24648 : Forces 16 158 17 [1,3,0,11,0,9,16,12,6,14,10,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x7cf62c7b14318926414834618830c2),(667,p 0x1f358b1e314824418820c2),(333,p 0x1f318b1e314824418820c2)] ?_
  decide +kernel

theorem step24649 : Forces 16 158 17 [1,3,0,11,0,9,0,12,6,14,10,16,8,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step22846 : Forces 16 158 16 [1,3,0,11,0,9,0,12,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24646⟩, True.intro⟩, step24647⟩, True.intro⟩, step24648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20763 : Forces 16 158 15 [1,3,0,11,0,9,0,12,6,14,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22846
  decide +kernel

theorem step20764 : Forces 16 158 15 [1,3,0,11,0,9,0,12,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step18778 : Forces 16 158 14 [1,3,0,11,0,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20760⟩, True.intro⟩, step20761⟩, True.intro⟩, step20762⟩, True.intro⟩, True.intro⟩, step20763⟩, True.intro⟩, step20764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14527 : Forces 16 158 13 [1,3,0,11,0,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18778
  decide +kernel

theorem step14528 : Forces 16 158 13 [1,3,0,11,0,9,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xf9ec58f6286b125d728e626394834618830c2),(666,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step14529 : Forces 16 158 13 [1,3,0,11,0,9,0,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8759 : Forces 16 158 12 [1,3,0,11,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14524⟩, True.intro⟩, step14525⟩, True.intro⟩, step14526⟩, step14527⟩, True.intro⟩, step14528⟩, True.intro⟩, step14529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14530 : Forces 16 158 13 [1,3,0,0,11,9,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14531 : Forces 16 158 13 [1,3,12,0,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14532 : Forces 16 158 13 [1,3,0,12,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20765 : Forces 16 158 15 [1,3,0,0,11,9,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20766 : Forces 16 158 15 [1,3,14,0,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20767 : Forces 16 158 15 [1,3,0,14,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cf62cf9aa4972d0714830941442083c618830c2),(208,p 0x3e7b166cc524b948389418420a34618830c2),(208,p 0x3e7b1664b524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step20768 : Forces 16 158 15 [1,3,0,0,11,9,12,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step20769 : Forces 16 158 15 [1,3,0,0,11,9,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step20770 : Forces 16 158 15 [1,3,0,0,11,9,12,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 13 32 ?_
  decide +kernel

theorem step18779 : Forces 16 158 14 [1,3,0,0,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20766⟩, step20767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20768⟩, True.intro⟩, step20769⟩, True.intro⟩, step20770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14533 : Forces 16 158 13 [1,3,0,0,11,9,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18779
  decide +kernel

theorem step20771 : Forces 16 158 15 [1,3,0,0,11,9,0,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e612728f34618830c2),(4,p 0xf9ec59b314916a41524e610728f34518828c2),(4,p 0xf98c5972d4914a41320e60e728b24418820c2),(2,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step20772 : Forces 16 158 15 [1,3,14,0,11,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step20773 : Forces 16 158 15 [1,3,0,14,11,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step20774 : Forces 16 158 15 [1,3,0,0,11,9,14,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20775 : Forces 16 158 15 [1,3,0,0,11,9,0,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step20776 : Forces 16 158 15 [1,3,0,0,11,9,0,12,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e612728f34618830c2),(4,p 0x1b314916a41524e610728f34518828c2),(4,p 0x172d4914a41320e60e728b24418820c2),(2,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step18780 : Forces 16 158 14 [1,3,0,0,11,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20772⟩, step20773⟩, True.intro⟩, True.intro⟩, step20774⟩, True.intro⟩, True.intro⟩, step20775⟩, True.intro⟩, step20776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14534 : Forces 16 158 13 [1,3,0,0,11,9,0,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18780
  decide +kernel

theorem step14535 : Forces 16 158 13 [1,3,0,0,11,9,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f62863125d728e612728f34618830c2),(370,p 0xc63088e73891c318818c2)] ?_
  decide +kernel

theorem step14536 : Forces 16 158 13 [1,3,0,0,11,9,0,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step8760 : Forces 16 158 12 [1,3,0,0,11,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14531⟩, step14532⟩, True.intro⟩, True.intro⟩, step14533⟩, step14534⟩, True.intro⟩, step14535⟩, True.intro⟩, step14536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14537 : Forces 16 158 13 [1,3,0,0,0,9,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14538 : Forces 16 158 13 [1,3,12,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20777 : Forces 16 158 15 [1,3,0,12,0,9,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20778 : Forces 16 158 15 [1,3,14,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20779 : Forces 16 158 15 [1,3,0,12,14,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20780 : Forces 16 158 15 [1,3,0,12,0,9,11,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step20781 : Forces 16 158 15 [1,3,0,12,0,9,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step20782 : Forces 16 158 15 [1,3,0,12,0,9,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18781 : Forces 16 158 14 [1,3,0,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20778⟩, True.intro⟩, step20779⟩, True.intro⟩, True.intro⟩, step20780⟩, True.intro⟩, step20781⟩, True.intro⟩, step20782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14539 : Forces 16 158 13 [1,3,0,12,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18781
  decide +kernel

theorem step20783 : Forces 16 158 15 [1,3,0,0,12,9,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20784 : Forces 16 158 15 [1,3,14,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20785 : Forces 16 158 15 [1,3,0,14,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20786 : Forces 16 158 15 [1,3,0,0,12,9,11,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step20787 : Forces 16 158 15 [1,3,0,0,12,9,11,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step20788 : Forces 16 158 15 [1,3,0,0,12,9,11,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 13 32 ?_
  decide +kernel

theorem step18782 : Forces 16 158 14 [1,3,0,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20784⟩, step20785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20786⟩, True.intro⟩, step20787⟩, True.intro⟩, step20788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14540 : Forces 16 158 13 [1,3,0,0,12,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18782
  decide +kernel

theorem step14541 : Forces 16 158 13 [1,3,0,0,0,9,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14542 : Forces 16 158 13 [1,3,0,0,0,9,11,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14543 : Forces 16 158 13 [1,3,0,0,0,9,11,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step8761 : Forces 16 158 12 [1,3,0,0,0,9,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14538⟩, step14539⟩, step14540⟩, True.intro⟩, True.intro⟩, step14541⟩, True.intro⟩, step14542⟩, True.intro⟩, step14543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14544 : Forces 16 158 13 [1,3,0,0,0,9,0,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step14545 : Forces 16 158 13 [1,3,12,0,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20789 : Forces 16 158 15 [1,3,0,12,0,9,0,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step20790 : Forces 16 158 15 [1,3,14,12,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step24650 : Forces 16 158 17 [1,3,0,12,14,9,0,11,6,0,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b520b94730939439c834618830c2),(4,p 0x7cf62cd98a48b520a92730839439c834518828c2),(4,p 0x3e63165cb52452904c839839ca24418820c2),(2,p 0x18c60a52839ce1c318818c2)] ?_
  decide +kernel

theorem step24651 : Forces 16 158 17 [1,3,16,12,14,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(333,p 0x7cf62cf9aa48b520a92730939439c8),(667,p 0x3e7b165cb52452904c839839ca),(2333,p 0xa52839ce)] ?_
  decide +kernel

theorem step24652 : Forces 16 158 17 [1,3,0,12,14,9,16,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(667,p 0x7cf62cc96a48b520528e2c518828c2),(666,p 0x3e6b165cb524529024418820c2)] ?_
  decide +kernel

theorem step24653 : Forces 16 158 17 [1,3,0,12,14,9,0,11,6,16,10,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step24654 : Forces 16 158 17 [1,3,0,12,14,9,0,11,6,0,10,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step22847 : Forces 16 158 16 [1,3,0,12,14,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24652⟩, True.intro⟩, True.intro⟩, step24653⟩, True.intro⟩, step24654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20791 : Forces 16 158 15 [1,3,0,12,14,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22847
  decide +kernel

theorem step20792 : Forces 16 158 15 [1,3,0,12,0,9,14,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step20793 : Forces 16 158 15 [1,3,0,12,0,9,0,11,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0x7cf62c7b143d891ac4172ce626414834618830c2),(833,p 0xf9ac59320e61a314824418820c2),(1667,p 0xe738529418c6)] ?_
  decide +kernel

theorem step20794 : Forces 16 158 15 [1,3,0,12,0,9,0,11,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step18783 : Forces 16 158 14 [1,3,0,12,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20790⟩, True.intro⟩, step20791⟩, True.intro⟩, step20792⟩, True.intro⟩, True.intro⟩, step20793⟩, True.intro⟩, step20794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14546 : Forces 16 158 13 [1,3,0,12,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18783
  decide +kernel

theorem step20795 : Forces 16 158 15 [1,3,0,0,12,9,0,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e612728f34618830c2),(4,p 0xf9ec59b314916a41524e610728f34518828c2),(4,p 0xf98c5972d4914a41320e60e728b24418820c2),(2,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step20796 : Forces 16 158 15 [1,3,14,0,12,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step20797 : Forces 16 158 15 [1,3,0,14,12,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(278,p 0x7cf62cf9aa48b520b94730939441c834618830c2),(555,p 0x7cf62cd98a48b520a92730939439c834618830c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step20798 : Forces 16 158 15 [1,3,0,0,12,9,14,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20799 : Forces 16 158 15 [1,3,0,0,12,9,0,11,6,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3e7b163d8a18c49728e612728f34618830c2),(370,p 0x318c0e73891c318818c2)] ?_
  decide +kernel

theorem step20800 : Forces 16 158 15 [1,3,0,0,12,9,0,11,6,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e612728f34618830c2),(4,p 0x1b314916a41524e610728f34518828c2),(4,p 0x172d4914a41320e60e728b24418820c2),(2,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step18784 : Forces 16 158 14 [1,3,0,0,12,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20796⟩, step20797⟩, True.intro⟩, True.intro⟩, step20798⟩, True.intro⟩, True.intro⟩, step20799⟩, True.intro⟩, step20800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14547 : Forces 16 158 13 [1,3,0,0,12,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18784
  decide +kernel

theorem step14548 : Forces 16 158 13 [1,3,0,0,0,9,12,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14549 : Forces 16 158 13 [1,3,0,0,0,9,0,11,6,12,10,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step14550 : Forces 16 158 13 [1,3,0,0,0,9,0,11,6,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step8762 : Forces 16 158 12 [1,3,0,0,0,9,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14545⟩, step14546⟩, step14547⟩, True.intro⟩, step14548⟩, True.intro⟩, True.intro⟩, step14549⟩, True.intro⟩, step14550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8763 : Forces 16 158 12 [1,3,0,0,0,9,0,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 9999 [(37,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(113,p 0x1f3d8b1ec50f624cae51cc4cf34618830c2),(412,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(112,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(487,p 0xc63099e39cc2c91c318818c2),(150,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step8764 : Forces 16 158 12 [1,3,0,0,0,9,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4018 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step8757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8758⟩, step8759⟩, step8760⟩, True.intro⟩, step8761⟩, step8762⟩, True.intro⟩, step8763⟩, True.intro⟩, step8764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4019 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7cd524caa51cc4cf34618830c2),(2,p 0x1d64b524aa641cc3cd24418820c2),(1,p 0x195ca524aa641cc3cd24418820c2),(1,p 0x1754a52499e39cc34b1c318818c2)] ?_
  decide +kernel

theorem step4020 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524b9683954cf34618830c2),(4,p 0x7df6cc524b94839344f34518828c2),(4,p 0x7d95cb524a9283913cb24418820c2),(2,p 0x657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4021 : Forces 16 158 11 [1,3,10,0,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

end Pure16L158

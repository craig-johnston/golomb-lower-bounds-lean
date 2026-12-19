import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8765 : Forces 16 158 12 [1,3,0,10,0,0,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41caa6394834618830c2),(4,p 0x3efb662925ca41c9a2394834518828c2),(4,p 0x3ecae5a9254941c89e294824418820c2),(2,p 0xcae529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8766 : Forces 16 158 12 [1,3,11,10,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8767 : Forces 16 158 12 [1,3,0,10,11,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 49 [(1,p 0x1f7df3d49325a0e54a31449883c718838c2),(3,p 0x1f7d92d492e520e4c731439882c518828c2),(1,p 0x1f6572d492a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step8768 : Forces 16 158 12 [1,3,0,10,0,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7df3d492e5a0e2d062641483c718838c2),(2,p 0x1f6d72d492a4a0e21061e314824418820c2),(1,p 0x1f6572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8769 : Forces 16 158 12 [1,3,0,10,0,0,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(256,p 0x1f7d9314916a40b51caa639482c518828c2),(513,p 0x1f7d92d4916a40b51c9a239482c518828c2),(513,p 0xfb2b96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step14551 : Forces 16 158 13 [1,3,0,10,0,0,9,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step14552 : Forces 16 158 13 [1,3,12,10,0,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14553 : Forces 16 158 13 [1,3,0,10,12,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 49 [(1,p 0xfbe7ad43d69325a0e54a31449883c718838c2),(3,p 0xfbe62d42d692e520e4c731439882c518828c2),(1,p 0xfb25ad42d692a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step14554 : Forces 16 158 13 [1,3,0,10,0,12,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(171,p 0xfbe7ad43d69325a0e2d062a49483c718838c2),(256,p 0xfbe6ad431692e520e25061e39482c518828c2),(342,p 0xfb25ad42d692a4a0e21061e314824418820c2),(513,p 0x7d92d6a16b49525071e314824418820c2),(513,p 0x5ad6)] ?_
  decide +kernel

theorem step14555 : Forces 16 158 13 [1,3,0,10,0,0,9,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0xfbe6ad4316916b40b59caa639482c518828c2),(953,p 0x3ec96b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step14556 : Forces 16 158 13 [1,3,0,10,0,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec58c62863125ca41c99e39482c518828c2),(1,p 0x421034529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step14557 : Forces 16 158 13 [1,3,0,10,0,0,9,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x7cd5a862d254a41c99e39482c518828c2),(476,p 0x6cc5a85ad254a41c99e394824418820c2),(477,p 0x6cb5a85ad254941c79e314824418820c2)] ?_
  decide +kernel

theorem step8770 : Forces 16 158 12 [1,3,0,10,0,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14552⟩, True.intro⟩, step14553⟩, step14554⟩, True.intro⟩, step14555⟩, True.intro⟩, True.intro⟩, step14556⟩, step14557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8771 : Forces 16 158 12 [1,3,0,10,0,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step8772 : Forces 16 158 12 [1,3,0,10,0,0,9,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 10000 [(769,p 0xfb662925ca41c9a2394834518828c2),(385,p 0xcae5a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step4022 : Forces 16 158 11 [1,3,0,10,0,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8766⟩, True.intro⟩, step8767⟩, step8768⟩, True.intro⟩, step8769⟩, True.intro⟩, step8770⟩, step8771⟩, step8772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8773 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8774 : Forces 16 158 12 [1,3,11,0,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8775 : Forces 16 158 12 [1,3,0,11,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 49 [(1,p 0x1f7df3d49325a0e54a31449883c718838c2),(3,p 0x1f7d92d492e520e4c731439882c518828c2),(1,p 0x1f6572d492a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step14558 : Forces 16 158 13 [1,3,0,0,10,11,9,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7df31492e5a0e290612828f34618830c2),(4,p 0x1f7db31492e520e250610828f34518828c2),(4,p 0xfb2b96a495250710830b24418820c2),(2,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14559 : Forces 16 158 13 [1,3,12,0,10,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14560 : Forces 16 158 13 [1,3,0,12,10,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(169,p 0xfbef9aa4972d0714830941442083c718838c2),(170,p 0x7df7cc524b96838a4184a0a34618830c2),(339,p 0x7df6cc524b948389418420a34518828c2),(339,p 0x3ecae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step14561 : Forces 16 158 13 [1,3,0,0,10,11,9,12,6,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step14562 : Forces 16 158 13 [1,3,0,0,10,11,9,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step20801 : Forces 16 158 15 [1,3,0,0,10,11,9,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20802 : Forces 16 158 15 [1,3,14,0,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20803 : Forces 16 158 15 [1,3,0,14,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20804 : Forces 16 158 15 [1,3,0,0,10,11,9,14,6,0,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step20805 : Forces 16 158 15 [1,3,0,0,10,11,9,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step20806 : Forces 16 158 15 [1,3,0,0,10,11,9,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 10004 [(244,p 0x1f39492e5a0e290612828f34618830c2),(488,p 0x1931492e520e250610828f34518828c2),(244,p 0xb96a495250710830b24418820c2),(244,p 0x1529491284091c318818c2)] ?_
  decide +kernel

theorem step18785 : Forces 16 158 14 [1,3,0,0,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20802⟩, step20803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20804⟩, True.intro⟩, step20805⟩, True.intro⟩, step20806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14563 : Forces 16 158 13 [1,3,0,0,10,11,9,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18785
  decide +kernel

theorem step14564 : Forces 16 158 13 [1,3,0,0,10,11,9,0,6,0,0,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step8776 : Forces 16 158 12 [1,3,0,0,10,11,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14559⟩, step14560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14561⟩, True.intro⟩, step14562⟩, step14563⟩, step14564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8777 : Forces 16 158 12 [1,3,0,0,10,0,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x1f7db314916a40b51c992628f2c518828c2),(2,p 0x1f7d92d4916a40a51c992628f2c518828c2),(3,p 0x1f7d92d4916a40a51c992628d2c518828c2),(4,p 0xfb2b96a48a52088e628b24418820c2),(1,p 0x6575ca52468c628b1c318818c2)] ?_
  decide +kernel

theorem step14565 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14566 : Forces 16 158 13 [1,3,12,0,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20807 : Forces 16 158 15 [1,3,0,12,10,0,9,0,6,11,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step20808 : Forces 16 158 15 [1,3,14,12,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step20809 : Forces 16 158 15 [1,3,0,12,10,14,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 80 [(4,p 0x7df3d6a1eb4972d0714830a4144a083c718838c2),(1,p 0x1f64b5a85ad254941c420c2c418820c2),(1,p 0xfb25ad42d692a4a0e2c418820c2),(1,p 0xfb25ad42d692a4a0e24418820c2)] ?_
  decide +kernel

theorem step20810 : Forces 16 158 15 [1,3,0,12,10,0,9,14,6,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x7df356a18b48b5a05ace54831439882c518828c2),(476,p 0x1f64b5a85ad2447314318824418820c2),(477,p 0xfb25ad42d6922398a24418820c2),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step24655 : Forces 16 158 17 [1,3,0,12,10,0,9,0,6,11,14,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step24656 : Forces 16 158 17 [1,3,16,12,10,0,9,0,6,11,14,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step24657 : Forces 16 158 17 [1,3,0,12,10,16,9,0,6,11,14,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step24658 : Forces 16 158 17 [1,3,0,12,10,0,9,16,6,11,14,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step24659 : Forces 16 158 17 [1,3,0,12,10,0,9,0,6,11,14,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22848 : Forces 16 158 16 [1,3,0,12,10,0,9,0,6,11,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step24655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24656⟩, True.intro⟩, True.intro⟩, step24657⟩, True.intro⟩, step24658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20811 : Forces 16 158 15 [1,3,0,12,10,0,9,0,6,11,14,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22848
  decide +kernel

theorem step20812 : Forces 16 158 15 [1,3,0,12,10,0,9,0,6,11,0,14,8,5,2] [] Required := by
  refine collision 3 5 11 13 22 ?_
  decide +kernel

theorem step18786 : Forces 16 158 14 [1,3,0,12,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20808⟩, True.intro⟩, True.intro⟩, step20809⟩, True.intro⟩, step20810⟩, True.intro⟩, True.intro⟩, step20811⟩, step20812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14567 : Forces 16 158 13 [1,3,0,12,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18786
  decide +kernel

theorem step14568 : Forces 16 158 13 [1,3,0,0,10,12,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14569 : Forces 16 158 13 [1,3,0,0,10,0,9,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 5001 [(263,p 0xfbe6ad4316916b40b59c992628f2c518828c2),(88,p 0x7db316a16b48b5a0990628f2c518828c2),(263,p 0x3ec96b50b5a488e628b24418820c2),(88,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step20813 : Forces 16 158 15 [1,3,0,0,10,0,9,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20814 : Forces 16 158 15 [1,3,14,0,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step24660 : Forces 16 158 17 [1,3,0,14,10,0,9,0,6,11,12,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step24661 : Forces 16 158 17 [1,3,16,14,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step24662 : Forces 16 158 17 [1,3,0,14,10,16,9,0,6,11,12,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1f3d8b1ec50d624b96838a4184a0a34618830c2),(715,p 0x842018c6),(714,p 0x18c6)] ?_
  decide +kernel

theorem step24663 : Forces 16 158 17 [1,3,0,14,10,0,9,16,6,11,12,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58d62863124c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step24664 : Forces 16 158 17 [1,3,0,14,10,0,9,0,6,11,12,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step22849 : Forces 16 158 16 [1,3,0,14,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step24660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24661⟩, True.intro⟩, True.intro⟩, step24662⟩, True.intro⟩, step24663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20815 : Forces 16 158 15 [1,3,0,14,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22849
  decide +kernel

theorem step20816 : Forces 16 158 15 [1,3,0,0,10,14,9,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step20817 : Forces 16 158 15 [1,3,0,0,10,0,9,14,6,11,12,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step20818 : Forces 16 158 15 [1,3,0,0,10,0,9,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step18787 : Forces 16 158 14 [1,3,0,0,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20814⟩, step20815⟩, True.intro⟩, step20816⟩, True.intro⟩, step20817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14570 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18787
  decide +kernel

theorem step14571 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x7cf5a87ad264b41ca9462913c718838c2),(1,p 0x7cd5a862d254a41c990628f2c518828c2),(2,p 0x64b5a85ad254941c78e628b24418820c2),(1,p 0x64b5a85ad254941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8778 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14566⟩, step14567⟩, True.intro⟩, step14568⟩, True.intro⟩, step14569⟩, True.intro⟩, True.intro⟩, step14570⟩, step14571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14572 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14573 : Forces 16 158 13 [1,3,12,0,10,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14574 : Forces 16 158 13 [1,3,0,12,10,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20819 : Forces 16 158 15 [1,3,0,0,10,12,9,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20820 : Forces 16 158 15 [1,3,14,0,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20821 : Forces 16 158 15 [1,3,0,14,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20822 : Forces 16 158 15 [1,3,0,0,10,12,9,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20823 : Forces 16 158 15 [1,3,0,0,10,12,9,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step20824 : Forces 16 158 15 [1,3,0,0,10,12,9,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step18788 : Forces 16 158 14 [1,3,0,0,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20820⟩, step20821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20822⟩, True.intro⟩, step20823⟩, True.intro⟩, step20824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14575 : Forces 16 158 13 [1,3,0,0,10,12,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18788
  decide +kernel

theorem step14576 : Forces 16 158 13 [1,3,0,0,10,0,9,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20825 : Forces 16 158 15 [1,3,0,0,10,0,9,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20826 : Forces 16 158 15 [1,3,14,0,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step24665 : Forces 16 158 17 [1,3,0,14,10,0,9,0,6,12,11,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step24666 : Forces 16 158 17 [1,3,16,14,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62c6b1431892e520e4c73143988),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step25771 : Forces 16 158 18 [1,3,0,14,10,16,9,0,6,12,11,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25772 : Forces 16 158 18 [1,3,17,14,10,16,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step25773 : Forces 16 158 18 [1,3,0,14,10,16,9,17,6,12,11,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25774 : Forces 16 158 18 [1,3,0,14,10,16,9,0,6,12,11,17,8,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step24667 : Forces 16 158 17 [1,3,0,14,10,16,9,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24668 : Forces 16 158 17 [1,3,0,14,10,0,9,16,6,12,11,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58d62863124c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step24669 : Forces 16 158 17 [1,3,0,14,10,0,9,0,6,12,11,16,8,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step22850 : Forces 16 158 16 [1,3,0,14,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step24665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24666⟩, True.intro⟩, True.intro⟩, step24667⟩, True.intro⟩, step24668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20827 : Forces 16 158 15 [1,3,0,14,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22850
  decide +kernel

theorem step20828 : Forces 16 158 15 [1,3,0,0,10,14,9,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step20829 : Forces 16 158 15 [1,3,0,0,10,0,9,14,6,12,11,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step20830 : Forces 16 158 15 [1,3,0,0,10,0,9,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step18789 : Forces 16 158 14 [1,3,0,0,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20826⟩, step20827⟩, True.intro⟩, step20828⟩, True.intro⟩, step20829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14577 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18789
  decide +kernel

theorem step14578 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8779 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step14572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14573⟩, step14574⟩, True.intro⟩, step14575⟩, True.intro⟩, step14576⟩, True.intro⟩, step14577⟩, True.intro⟩, step14578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8780 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0xfb662925ca41c990628f34518828c2),(454,p 0xfb6629254a41c990628d2c518828c2),(455,p 0xbaa52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4023 : Forces 16 158 11 [1,3,0,0,10,0,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8774⟩, step8775⟩, True.intro⟩, step8776⟩, True.intro⟩, step8777⟩, True.intro⟩, step8778⟩, step8779⟩, step8780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8781 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41c520c4cf34618830c2),(4,p 0x3efb662925ca41c4a0c44f34518828c2),(4,p 0x3ecae5a9254941c420c3cb24418820c2),(2,p 0x195ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step8782 : Forces 16 158 12 [1,3,11,0,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8783 : Forces 16 158 12 [1,3,0,11,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7df3d492e5a0e2d062641483c718838c2),(2,p 0x1f6d72d492a4a0e21061e314824418820c2),(1,p 0x1f6572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14579 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7df31492e5a0e290612828f34618830c2),(4,p 0x1f7db31492e520e250610828f34518828c2),(4,p 0xfb2b96a495250710830b24418820c2),(2,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14580 : Forces 16 158 13 [1,3,12,0,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14581 : Forces 16 158 13 [1,3,0,12,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(169,p 0xfbef9aa4972d0714830941442083c718838c2),(170,p 0x7df7cc524b96838a4184a0a34618830c2),(339,p 0x7df6cc524b948389418420a34518828c2),(339,p 0x3ecae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step14582 : Forces 16 158 13 [1,3,0,0,11,10,9,12,6,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step14583 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step20831 : Forces 16 158 15 [1,3,0,0,11,10,9,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20832 : Forces 16 158 15 [1,3,14,0,11,10,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20833 : Forces 16 158 15 [1,3,0,14,11,10,9,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20834 : Forces 16 158 15 [1,3,0,0,11,10,9,14,6,0,12,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20835 : Forces 16 158 15 [1,3,0,0,11,10,9,0,6,14,12,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step20836 : Forces 16 158 15 [1,3,0,0,11,10,9,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 10004 [(244,p 0x1f39492e5a0e290612828f34618830c2),(488,p 0x1931492e520e250610828f34518828c2),(244,p 0xb96a495250710830b24418820c2),(244,p 0x1529491284091c318818c2)] ?_
  decide +kernel

theorem step18790 : Forces 16 158 14 [1,3,0,0,11,10,9,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20832⟩, step20833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20834⟩, True.intro⟩, step20835⟩, True.intro⟩, step20836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14584 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18790
  decide +kernel

theorem step14585 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,0,0,12,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7df35492e5a0e290610828f34618830c2),(58,p 0x7dd31492e520e250610828f34518828c2),(174,p 0x7db31492e520e250610828f34518828c2),(173,p 0x7db2d492e520e250610828f2c518828c2),(405,p 0x36b96a495250710830d24418820c2),(404,p 0x175ca524990838b1c318818c2),(87,p 0x17294a1084091c318818c2),(144,p 0x2e529421081218c6)] ?_
  decide +kernel

theorem step8784 : Forces 16 158 12 [1,3,0,0,11,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14580⟩, step14581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14582⟩, True.intro⟩, step14583⟩, step14584⟩, step14585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8785 : Forces 16 158 12 [1,3,0,0,0,10,9,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7d95cb52452903cb24418820c2),(1666,p 0x657294a1a2108)] ?_
  decide +kernel

theorem step8786 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 10008 [(165,p 0x1f7cf5a87ad264b41c5a0c5533c718838c2),(247,p 0x1f7cf5a87ad25cb41c520c4cf34618830c2),(576,p 0x1f64b5a85ad254941c420c3cd24418820c2),(370,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step14586 : Forces 16 158 13 [1,3,0,0,0,10,9,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14587 : Forces 16 158 13 [1,3,12,0,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20837 : Forces 16 158 15 [1,3,0,12,0,10,9,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20838 : Forces 16 158 15 [1,3,14,12,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20839 : Forces 16 158 15 [1,3,0,12,14,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(371,p 0x1f358b2e5a9254941c420c24418820c2),(370,p 0x1f318b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step20840 : Forces 16 158 15 [1,3,0,12,0,10,9,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24670 : Forces 16 158 17 [1,3,0,12,0,10,9,0,6,14,11,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24671 : Forces 16 158 17 [1,3,16,12,0,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step25775 : Forces 16 158 18 [1,3,0,12,16,10,9,0,6,14,11,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25776 : Forces 16 158 18 [1,3,17,12,16,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step25777 : Forces 16 158 18 [1,3,0,12,16,10,9,17,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step25778 : Forces 16 158 18 [1,3,0,12,16,10,9,0,6,14,11,17,8,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step24672 : Forces 16 158 17 [1,3,0,12,16,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24673 : Forces 16 158 17 [1,3,0,12,0,10,9,16,6,14,11,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step24674 : Forces 16 158 17 [1,3,0,12,0,10,9,0,6,14,11,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22851 : Forces 16 158 16 [1,3,0,12,0,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step24670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24671⟩, True.intro⟩, step24672⟩, True.intro⟩, True.intro⟩, step24673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20841 : Forces 16 158 15 [1,3,0,12,0,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22851
  decide +kernel

theorem step20842 : Forces 16 158 15 [1,3,0,12,0,10,9,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 10004 [(233,p 0x1f31492e5a0e290622394834618830c2),(232,p 0x1b31492e520e250622394834518828c2),(233,p 0x1b2d492e520e25061e39482c518828c2),(465,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18791 : Forces 16 158 14 [1,3,0,12,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20838⟩, True.intro⟩, step20839⟩, True.intro⟩, True.intro⟩, step20840⟩, True.intro⟩, step20841⟩, True.intro⟩, step20842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14588 : Forces 16 158 13 [1,3,0,12,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18791
  decide +kernel

theorem step20843 : Forces 16 158 15 [1,3,0,0,12,10,9,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20844 : Forces 16 158 15 [1,3,14,0,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20845 : Forces 16 158 15 [1,3,0,14,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10005 [(268,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(357,p 0x3e7b166cc524b9483894184a0a34618830c2),(89,p 0x3e7b166cc524b948389418420a34518828c2),(90,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20846 : Forces 16 158 15 [1,3,0,0,12,10,9,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4814a38f2c518828c2),(477,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step20847 : Forces 16 158 15 [1,3,0,0,12,10,9,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step20848 : Forces 16 158 15 [1,3,0,0,12,10,9,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step18792 : Forces 16 158 14 [1,3,0,0,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20844⟩, step20845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20846⟩, True.intro⟩, step20847⟩, True.intro⟩, step20848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14589 : Forces 16 158 13 [1,3,0,0,12,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18792
  decide +kernel

theorem step14590 : Forces 16 158 13 [1,3,0,0,0,10,9,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14591 : Forces 16 158 13 [1,3,0,0,0,10,9,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14592 : Forces 16 158 13 [1,3,0,0,0,10,9,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8787 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step14586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14587⟩, step14588⟩, step14589⟩, True.intro⟩, True.intro⟩, step14590⟩, True.intro⟩, step14591⟩, True.intro⟩, step14592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8788 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step4024 : Forces 16 158 11 [1,3,0,0,0,10,9,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8782⟩, step8783⟩, step8784⟩, True.intro⟩, True.intro⟩, step8785⟩, True.intro⟩, step8786⟩, step8787⟩, step8788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4025 : Forces 16 158 11 [1,3,0,0,0,0,9,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(370,p 0x3efb662922d4816a3954d12c518828c2),(371,p 0x3efb25a922d4816a39344f2c518828c2),(370,p 0x1f6572d4914a4113cb24418820c2),(370,p 0x32b94a50d2c91c318818c2)] ?_
  decide +kernel

end Pure16L158

import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3210 : Forces 16 158 11 [1,3,0,8,0,0,6,0,0,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7d95cb41caa6394834618830c2),(4,p 0x7df6d95ca41c9a2394834518828c2),(4,p 0x7d95d754941c89e294824418820c2),(2,p 0x65755321081a294a1c318818c2)] ?_
  decide +kernel

theorem step3211 : Forces 16 158 11 [1,3,10,8,0,0,6,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step3212 : Forces 16 158 11 [1,3,0,8,10,0,6,0,0,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x3efb6cae520e4c8314398834518828c2),(167,p 0x3ecaebaa520e4c831439882c518828c2),(167,p 0xbaa990840631818c6)] ?_
  decide +kernel

theorem step3213 : Forces 16 158 11 [1,3,0,8,0,10,6,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step3214 : Forces 16 158 11 [1,3,0,8,0,0,6,10,0,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step3215 : Forces 16 158 11 [1,3,0,8,0,0,6,0,10,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x3efbe7a925cb41cba641483c718838c2),(128,p 0x3efb662925ca41c99e39482c518828c2),(513,p 0x3efb25a925ca41c99e39482c518828c2),(385,p 0x3ecae5a9254941c89e314824418820c2),(128,p 0x5ca528318c)] ?_
  decide +kernel

theorem step7095 : Forces 16 158 12 [1,3,0,8,0,0,6,0,0,10,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41caa6394834618830c2),(4,p 0x3ef9ab5195ca41c9a2394834518828c2),(4,p 0x3ec96b51754941c89e294824418820c2),(2,p 0xc96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step7096 : Forces 16 158 12 [1,3,11,8,0,0,6,0,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7097 : Forces 16 158 12 [1,3,0,8,11,0,6,0,0,10,0,0,9,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1f7cd5a8cae520e4c8314398834518828c2),(172,p 0x1f6cc5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12596 : Forces 16 158 13 [1,3,0,8,0,11,6,0,0,10,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8cae5a0e290626394834618830c2),(4,p 0x1f7cd5a8cae520e250622394834518828c2),(4,p 0x1f64b5a8baa4a0e21061e294824418820c2),(2,p 0x325ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step12597 : Forces 16 158 13 [1,3,12,8,0,11,6,0,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12598 : Forces 16 158 13 [1,3,0,8,12,11,6,0,0,10,0,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d6a32b96838a4184a0a34618830c2),(4,p 0x7df356a32b948389418420a34518828c2),(4,p 0x3ec96b51754941c420c24418820c2),(2,p 0x192d6b2642101c318818c2)] ?_
  decide +kernel

theorem step12599 : Forces 16 158 13 [1,3,0,8,0,11,6,12,0,10,0,0,9,5,2] [] Required := by
  refine priced 25 [(2,p 0xfbe6ad45cb4a0524e25262239482c518828c2),(1,p 0x7d92d6a2e525025271e294824418820c2),(1,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step12600 : Forces 16 158 13 [1,3,0,8,0,11,6,0,12,10,0,0,9,5,2] [] Required := by
  refine priced 10005 [(156,p 0xfbe7ad435692e5a0e29062641483c718838c2),(157,p 0xfbe7ad435692e5a0e29062641483c618830c2),(468,p 0xfb662d42d692a4a0e21061e314824418820c2),(469,p 0xfb25ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step17559 : Forces 16 158 14 [1,3,0,8,0,11,6,0,0,10,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f628cae5a0e290626394834618830c2),(4,p 0xf9ec58d628cae520e250622394834518828c2),(4,p 0x7cc62cbaa4a0e21061e294824418820c2),(2,p 0x63184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step17560 : Forces 16 158 14 [1,3,13,8,0,11,6,0,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17561 : Forces 16 158 14 [1,3,0,8,13,11,6,0,0,10,12,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a32b96838a4184a0a34618830c2),(4,p 0x3e7b16358a32b948389418420a34518828c2),(4,p 0xf98c59754941c420c24418820c2),(2,p 0x318c2642101c318818c2)] ?_
  decide +kernel

theorem step17562 : Forces 16 158 14 [1,3,0,8,0,11,6,13,0,10,12,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf62c6b145cb4a0524e25262239482c518828c2),(666,p 0x1f318b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step22009 : Forces 16 158 16 [1,3,0,8,0,11,6,0,13,10,12,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22010 : Forces 16 158 16 [1,3,15,8,0,11,6,0,13,10,12,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step22011 : Forces 16 158 16 [1,3,0,8,15,11,6,0,13,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step22012 : Forces 16 158 16 [1,3,0,8,0,11,6,15,13,10,12,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3e7b16358a2239482c518828c2),(666,p 0x1f318b1e314824418820c2)] ?_
  decide +kernel

theorem step22013 : Forces 16 158 16 [1,3,0,8,0,11,6,0,13,10,12,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20070 : Forces 16 158 15 [1,3,0,8,0,11,6,0,13,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step22009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22010⟩, True.intro⟩, step22011⟩, True.intro⟩, True.intro⟩, step22012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17563 : Forces 16 158 14 [1,3,0,8,0,11,6,0,13,10,12,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20070
  decide +kernel

theorem step17564 : Forces 16 158 14 [1,3,0,8,0,11,6,0,0,10,12,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step12601 : Forces 16 158 13 [1,3,0,8,0,11,6,0,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17560⟩, True.intro⟩, step17561⟩, True.intro⟩, True.intro⟩, step17562⟩, step17563⟩, True.intro⟩, True.intro⟩, step17564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12602 : Forces 16 158 13 [1,3,0,8,0,11,6,0,0,10,0,12,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0x7cf5a8cae5a0e290622394834618830c2),(232,p 0x7cd5a8cae520e250622394834518828c2),(233,p 0x7cd5a8bae520e25061e39482c518828c2),(465,p 0x64b5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step7098 : Forces 16 158 12 [1,3,0,8,0,11,6,0,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12597⟩, True.intro⟩, step12598⟩, True.intro⟩, True.intro⟩, step12599⟩, step12600⟩, True.intro⟩, step12601⟩, step12602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7099 : Forces 16 158 12 [1,3,0,8,0,0,6,11,0,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(90,p 0x1f7cd5a8b96940a49c9a239482c518828c2),(721,p 0x1f7cc5a8b96940a49c9a239482c518828c2),(90,p 0x1f7cc5a8b94940949c89e314824418820c2),(360,p 0x1f64b5a8b94940949c89e294824418820c2),(361,p 0xb5ac318c)] ?_
  decide +kernel

theorem step12603 : Forces 16 158 13 [1,3,0,8,0,0,6,0,11,10,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step12604 : Forces 16 158 13 [1,3,12,8,0,0,6,0,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12605 : Forces 16 158 13 [1,3,0,8,12,0,6,0,11,10,0,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17565 : Forces 16 158 14 [1,3,0,8,0,12,6,0,11,10,0,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step17566 : Forces 16 158 14 [1,3,13,8,0,12,6,0,11,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17567 : Forces 16 158 14 [1,3,0,8,13,12,6,0,11,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17568 : Forces 16 158 14 [1,3,0,8,0,12,6,13,11,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0x3ef9eb50c5a45ad02d6722394834618830c2),(232,p 0x1f7cd5a862d22d6822394834518828c2),(233,p 0x1f7cd5a85ad22d681e39482c518828c2),(232,p 0xfb25ad42d691e314824418820c2),(233,p 0xeb25ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22014 : Forces 16 158 16 [1,3,0,8,0,12,6,0,11,10,13,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22015 : Forces 16 158 16 [1,3,15,8,0,12,6,0,11,10,13,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step22016 : Forces 16 158 16 [1,3,0,8,15,12,6,0,11,10,13,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22017 : Forces 16 158 16 [1,3,0,8,0,12,6,15,11,10,13,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22018 : Forces 16 158 16 [1,3,0,8,0,12,6,0,11,10,13,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20071 : Forces 16 158 15 [1,3,0,8,0,12,6,0,11,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step22014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22015⟩, True.intro⟩, step22016⟩, True.intro⟩, True.intro⟩, step22017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17569 : Forces 16 158 14 [1,3,0,8,0,12,6,0,11,10,13,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20071
  decide +kernel

theorem step17570 : Forces 16 158 14 [1,3,0,8,0,12,6,0,11,10,0,13,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0x3e7ad431692e5a0e290622394834618830c2),(232,p 0x3e6ad431692e520e250622394834518828c2),(233,p 0x3e6ad42d692e520e25061e39482c518828c2),(465,p 0x325ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12606 : Forces 16 158 13 [1,3,0,8,0,12,6,0,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step17565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17566⟩, True.intro⟩, step17567⟩, True.intro⟩, True.intro⟩, step17568⟩, True.intro⟩, True.intro⟩, step17569⟩, step17570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12607 : Forces 16 158 13 [1,3,0,8,0,0,6,12,11,10,0,0,9,5,2] [] Required := by
  refine priced 25 [(2,p 0x7df356a16b48b5a09a239482c518828c2),(1,p 0x3ec96b50b5a489e294824418820c2),(1,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step17571 : Forces 16 158 14 [1,3,0,8,0,0,6,0,11,10,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17572 : Forces 16 158 14 [1,3,13,8,0,0,6,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17573 : Forces 16 158 14 [1,3,0,8,13,0,6,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step22019 : Forces 16 158 16 [1,3,0,8,0,13,6,0,11,10,12,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22020 : Forces 16 158 16 [1,3,15,8,0,13,6,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step22021 : Forces 16 158 16 [1,3,0,8,15,13,6,0,11,10,12,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22022 : Forces 16 158 16 [1,3,0,8,0,13,6,15,11,10,12,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22023 : Forces 16 158 16 [1,3,0,8,0,13,6,0,11,10,12,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20072 : Forces 16 158 15 [1,3,0,8,0,13,6,0,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step22019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22020⟩, True.intro⟩, step22021⟩, True.intro⟩, True.intro⟩, step22022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17574 : Forces 16 158 14 [1,3,0,8,0,13,6,0,11,10,12,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20072
  decide +kernel

theorem step17575 : Forces 16 158 14 [1,3,0,8,0,0,6,13,11,10,12,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0x7cc62c89e294824418820c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step17576 : Forces 16 158 14 [1,3,0,8,0,0,6,0,11,10,12,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step12608 : Forces 16 158 13 [1,3,0,8,0,0,6,0,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17572⟩, True.intro⟩, step17573⟩, step17574⟩, True.intro⟩, step17575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12609 : Forces 16 158 13 [1,3,0,8,0,0,6,0,11,10,0,12,9,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step7100 : Forces 16 158 12 [1,3,0,8,0,0,6,0,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12604⟩, True.intro⟩, step12605⟩, step12606⟩, True.intro⟩, step12607⟩, True.intro⟩, True.intro⟩, step12608⟩, step12609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12610 : Forces 16 158 13 [1,3,0,8,0,0,6,0,0,10,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5195cb41caa6394834618830c2),(4,p 0x1f3d8b1ac5195ca41c9a2394834518828c2),(4,p 0xf98c59754941c89e294824418820c2),(2,p 0x18c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step12611 : Forces 16 158 13 [1,3,12,8,0,0,6,0,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12612 : Forces 16 158 13 [1,3,0,8,12,0,6,0,0,10,11,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0xf9ec58f628dae5a0e549314418834618830c2),(143,p 0xf9ec58d628cae520e4c8314398834518828c2),(142,p 0xf9ec58d628bae520e4c831439882c518828c2),(143,p 0xf9ac58c628bae520e44731439882c518828c2),(286,p 0xf9ac58c628baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17577 : Forces 16 158 14 [1,3,0,8,0,12,6,0,0,10,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f628cae5a0e290626394834618830c2),(4,p 0xf9ec58d628cae520e250622394834518828c2),(4,p 0x7cc62cbaa4a0e21061e294824418820c2),(2,p 0x63184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step17578 : Forces 16 158 14 [1,3,13,8,0,12,6,0,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17579 : Forces 16 158 14 [1,3,0,8,13,12,6,0,0,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step17580 : Forces 16 158 14 [1,3,0,8,0,12,6,13,0,10,11,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf62c6b145cb4a0524e25262239482c518828c2),(666,p 0x1f318b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step22024 : Forces 16 158 16 [1,3,0,8,0,12,6,0,13,10,11,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22025 : Forces 16 158 16 [1,3,15,8,0,12,6,0,13,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step22026 : Forces 16 158 16 [1,3,0,8,15,12,6,0,13,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step22027 : Forces 16 158 16 [1,3,0,8,0,12,6,15,13,10,11,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22028 : Forces 16 158 16 [1,3,0,8,0,12,6,0,13,10,11,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20073 : Forces 16 158 15 [1,3,0,8,0,12,6,0,13,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22025⟩, True.intro⟩, step22026⟩, True.intro⟩, True.intro⟩, step22027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17581 : Forces 16 158 14 [1,3,0,8,0,12,6,0,13,10,11,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20073
  decide +kernel

theorem step17582 : Forces 16 158 14 [1,3,0,8,0,12,6,0,0,10,11,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0xcae5a0e290626394834618830c2),(4,p 0xcae520e250622394834518828c2),(4,p 0xbaa4a0e21061e294824418820c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step12613 : Forces 16 158 13 [1,3,0,8,0,12,6,0,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17578⟩, True.intro⟩, step17579⟩, True.intro⟩, True.intro⟩, step17580⟩, step17581⟩, True.intro⟩, True.intro⟩, step17582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12614 : Forces 16 158 13 [1,3,0,8,0,0,6,12,0,10,11,0,9,5,2] [] Required := by
  refine priced 25 [(2,p 0xf9ec58d628b96940a49c9a239482c518828c2),(1,p 0x7cc62cb94940949c89e294824418820c2),(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step17583 : Forces 16 158 14 [1,3,0,8,0,0,6,0,12,10,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17584 : Forces 16 158 14 [1,3,13,8,0,0,6,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17585 : Forces 16 158 14 [1,3,0,8,13,0,6,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step22029 : Forces 16 158 16 [1,3,0,8,0,13,6,0,12,10,11,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22030 : Forces 16 158 16 [1,3,15,8,0,13,6,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step22031 : Forces 16 158 16 [1,3,0,8,15,13,6,0,12,10,11,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22032 : Forces 16 158 16 [1,3,0,8,0,13,6,15,12,10,11,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22033 : Forces 16 158 16 [1,3,0,8,0,13,6,0,12,10,11,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20074 : Forces 16 158 15 [1,3,0,8,0,13,6,0,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22030⟩, True.intro⟩, step22031⟩, True.intro⟩, True.intro⟩, step22032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17586 : Forces 16 158 14 [1,3,0,8,0,13,6,0,12,10,11,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20074
  decide +kernel

theorem step17587 : Forces 16 158 14 [1,3,0,8,0,0,6,13,12,10,11,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step17588 : Forces 16 158 14 [1,3,0,8,0,0,6,0,12,10,11,13,9,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step12615 : Forces 16 158 13 [1,3,0,8,0,0,6,0,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17584⟩, True.intro⟩, step17585⟩, step17586⟩, True.intro⟩, step17587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12616 : Forces 16 158 13 [1,3,0,8,0,0,6,0,0,10,11,12,9,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step7101 : Forces 16 158 12 [1,3,0,8,0,0,6,0,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step12610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12611⟩, True.intro⟩, step12612⟩, step12613⟩, True.intro⟩, step12614⟩, step12615⟩, True.intro⟩, True.intro⟩, step12616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7102 : Forces 16 158 12 [1,3,0,8,0,0,6,0,0,10,0,11,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0xf9eb5195cb41caa2394834618830c2),(232,p 0xf9ab5195ca41c9a2394834518828c2),(233,p 0xf9ab5175ca41c99e39482c518828c2),(465,p 0xc96b51754941c89e314824418820c2)] ?_
  decide +kernel

theorem step3216 : Forces 16 158 11 [1,3,0,8,0,0,6,0,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7096⟩, True.intro⟩, step7097⟩, step7098⟩, True.intro⟩, step7099⟩, step7100⟩, True.intro⟩, step7101⟩, step7102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7103 : Forces 16 158 12 [1,3,0,8,0,0,6,0,0,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41caa6394834618830c2),(4,p 0x3e7b166d95ca41c9a2394834518828c2),(4,p 0x3e63165d754941c89e294824418820c2),(2,p 0x631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step7104 : Forces 16 158 12 [1,3,11,8,0,0,6,0,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7105 : Forces 16 158 12 [1,3,0,8,11,0,6,0,0,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(24,p 0x1f3d8b36cae5a0e54931441883c718838c2),(95,p 0x1f3d8b36cae5a0e4c8314398834518828c2),(717,p 0x1f3d8b36cae520e4c8314398834518828c2),(24,p 0x1f3d8b32bae520e4c8314398834518828c2),(96,p 0x1f318b2ebae520e4c8314398834518828c2),(36,p 0x1b318b2ebaa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12617 : Forces 16 158 13 [1,3,0,8,0,11,6,0,0,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ecae5a0e290626394834618830c2),(4,p 0x1f3d8b36cae520e250622394834518828c2),(4,p 0x1f318b2ebaa4a0e21061e294824418820c2),(2,p 0x18c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step12618 : Forces 16 158 13 [1,3,12,8,0,11,6,0,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12619 : Forces 16 158 13 [1,3,0,8,12,11,6,0,0,0,10,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cfb2b96838a4184a0a34618830c2),(4,p 0x7cf62cdb2b948389418420a34518828c2),(4,p 0x3e63165d754941c420c24418820c2),(2,p 0xc630aa642101c318818c2)] ?_
  decide +kernel

theorem step12620 : Forces 16 158 13 [1,3,0,8,0,11,6,12,0,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(500,p 0xf9ec59f64b4a05a4e292622414834618830c2),(500,p 0xf9ac5975ca4a04a4e25261e314824418820c2),(167,p 0x3663165d525281a294824418820c2)] ?_
  decide +kernel

theorem step12621 : Forces 16 158 13 [1,3,0,8,0,11,6,0,12,0,10,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0xf9ec59f39492e5a0e2d062641483c718838c2),(3,p 0xf9ac5972d492a4a0e21061e314824418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step17589 : Forces 16 158 14 [1,3,0,8,0,11,6,0,0,12,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f628cae5a0e290626394834618830c2),(4,p 0xf9ec58d628cae520e250622394834518828c2),(4,p 0x7cc62cbaa4a0e21061e294824418820c2),(2,p 0x63184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step17590 : Forces 16 158 14 [1,3,13,8,0,11,6,0,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17591 : Forces 16 158 14 [1,3,0,8,13,11,6,0,0,12,10,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a32b96838a4184a0a34618830c2),(4,p 0x3e7b16358a32b948389418420a34518828c2),(4,p 0xf98c59754941c420c24418820c2),(2,p 0x318c2642101c318818c2)] ?_
  decide +kernel

theorem step17592 : Forces 16 158 14 [1,3,0,8,0,11,6,13,0,12,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf62c6b145cb4a0524e25262239482c518828c2),(666,p 0x1f318b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step22034 : Forces 16 158 16 [1,3,0,8,0,11,6,0,13,12,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22035 : Forces 16 158 16 [1,3,15,8,0,11,6,0,13,12,10,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c608420294a)] ?_
  decide +kernel

theorem step22036 : Forces 16 158 16 [1,3,0,8,15,11,6,0,13,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22037 : Forces 16 158 16 [1,3,0,8,0,11,6,15,13,12,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3e7b16358a2239482c518828c2),(666,p 0x1f318b1e314824418820c2)] ?_
  decide +kernel

theorem step22038 : Forces 16 158 16 [1,3,0,8,0,11,6,0,13,12,10,15,9,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step20075 : Forces 16 158 15 [1,3,0,8,0,11,6,0,13,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22035⟩, True.intro⟩, step22036⟩, True.intro⟩, True.intro⟩, step22037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17593 : Forces 16 158 14 [1,3,0,8,0,11,6,0,13,12,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20075
  decide +kernel

theorem step17594 : Forces 16 158 14 [1,3,0,8,0,11,6,0,0,12,10,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step12622 : Forces 16 158 13 [1,3,0,8,0,11,6,0,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17590⟩, True.intro⟩, step17591⟩, True.intro⟩, True.intro⟩, step17592⟩, step17593⟩, True.intro⟩, True.intro⟩, step17594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12623 : Forces 16 158 13 [1,3,0,8,0,11,6,0,0,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ecae5a0e290626394834618830c2),(4,p 0x36cae520e250622394834518828c2),(4,p 0x2ebaa4a0e21061e294824418820c2),(2,p 0x154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step7106 : Forces 16 158 12 [1,3,0,8,0,11,6,0,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12618⟩, True.intro⟩, step12619⟩, True.intro⟩, True.intro⟩, step12620⟩, step12621⟩, step12622⟩, True.intro⟩, step12623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7107 : Forces 16 158 12 [1,3,0,8,0,0,6,11,0,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b36c96940a49c9a2394834518828c2),(1,p 0x1f3d8b32b96940a49c9a239482c518828c2),(1,p 0x1f318b2eb94940949c89e294824418820c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step7108 : Forces 16 158 12 [1,3,0,8,0,0,6,0,11,0,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step12624 : Forces 16 158 13 [1,3,0,8,0,0,6,0,0,11,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5195cb41caa6394834618830c2),(4,p 0x1f3d8b1ac5195ca41c9a2394834518828c2),(4,p 0xf98c59754941c89e294824418820c2),(2,p 0x18c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step12625 : Forces 16 158 13 [1,3,12,8,0,0,6,0,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12626 : Forces 16 158 13 [1,3,0,8,12,0,6,0,0,11,10,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0xf9ec58f628dae5a0e549314418834618830c2),(143,p 0xf9ec58d628cae520e4c8314398834518828c2),(142,p 0xf9ec58d628bae520e4c831439882c518828c2),(143,p 0xf9ac58c628bae520e44731439882c518828c2),(286,p 0xf9ac58c628baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17595 : Forces 16 158 14 [1,3,0,8,0,12,6,0,0,11,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f628cae5a0e290626394834618830c2),(4,p 0xf9ec58d628cae520e250622394834518828c2),(4,p 0x7cc62cbaa4a0e21061e294824418820c2),(2,p 0x63184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step17596 : Forces 16 158 14 [1,3,13,8,0,12,6,0,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17597 : Forces 16 158 14 [1,3,0,8,13,12,6,0,0,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step17598 : Forces 16 158 14 [1,3,0,8,0,12,6,13,0,11,10,0,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf62c6b145cb4a0524e25262239482c518828c2),(666,p 0x1f318b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step22039 : Forces 16 158 16 [1,3,0,8,0,12,6,0,13,11,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22040 : Forces 16 158 16 [1,3,15,8,0,12,6,0,13,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step22041 : Forces 16 158 16 [1,3,0,8,15,12,6,0,13,11,10,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22042 : Forces 16 158 16 [1,3,0,8,0,12,6,15,13,11,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22043 : Forces 16 158 16 [1,3,0,8,0,12,6,0,13,11,10,15,9,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step20076 : Forces 16 158 15 [1,3,0,8,0,12,6,0,13,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22040⟩, True.intro⟩, step22041⟩, True.intro⟩, True.intro⟩, step22042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17599 : Forces 16 158 14 [1,3,0,8,0,12,6,0,13,11,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20076
  decide +kernel

theorem step17600 : Forces 16 158 14 [1,3,0,8,0,12,6,0,0,11,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0xcae5a0e290626394834618830c2),(4,p 0xcae520e250622394834518828c2),(4,p 0xbaa4a0e21061e294824418820c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step12627 : Forces 16 158 13 [1,3,0,8,0,12,6,0,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step17595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17596⟩, True.intro⟩, step17597⟩, True.intro⟩, True.intro⟩, step17598⟩, step17599⟩, True.intro⟩, True.intro⟩, step17600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12628 : Forces 16 158 13 [1,3,0,8,0,0,6,12,0,11,10,0,9,5,2] [] Required := by
  refine priced 25 [(2,p 0xf9ec58d628b96940a49c9a239482c518828c2),(1,p 0x7cc62cb94940949c89e294824418820c2),(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step12629 : Forces 16 158 13 [1,3,0,8,0,0,6,0,12,11,10,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63145ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step12630 : Forces 16 158 13 [1,3,0,8,0,0,6,0,0,11,10,12,9,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step7109 : Forces 16 158 12 [1,3,0,8,0,0,6,0,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12625⟩, True.intro⟩, step12626⟩, step12627⟩, True.intro⟩, step12628⟩, step12629⟩, True.intro⟩, True.intro⟩, step12630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7110 : Forces 16 158 12 [1,3,0,8,0,0,6,0,0,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41caa6394834618830c2),(4,p 0x6d95ca41c9a2394834518828c2),(4,p 0x5d754941c89e294824418820c2),(2,p 0x55321081a294a1c318818c2)] ?_
  decide +kernel

theorem step3217 : Forces 16 158 11 [1,3,0,8,0,0,6,0,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step7103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7104⟩, True.intro⟩, step7105⟩, step7106⟩, True.intro⟩, step7107⟩, step7108⟩, step7109⟩, True.intro⟩, step7110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3218 : Forces 16 158 11 [1,3,0,8,0,0,6,0,0,0,0,10,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0x1f7d95cb41caa2394834618830c2),(232,p 0x1f6d95ca41c9a2394834518828c2),(233,p 0x1f6d75ca41c99e39482c518828c2),(465,p 0x195d754941c89e314824418820c2)] ?_
  decide +kernel

theorem step1368 : Forces 16 158 10 [1,3,0,8,0,0,6,0,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step3210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3211⟩, True.intro⟩, step3212⟩, step3213⟩, True.intro⟩, step3214⟩, step3215⟩, step3216⟩, step3217⟩, step3218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1369 : Forces 16 158 10 [1,3,0,0,8,0,6,0,0,0,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7d95cb41ca92628f34618830c2),(4,p 0x1f7df6d95ca41c990628f34518828c2),(4,p 0x1f7d95d754941c88e628b24418820c2),(2,p 0x1f65755321080c63091c318818c2)] ?_
  decide +kernel

theorem step3219 : Forces 16 158 11 [1,3,9,0,8,0,6,0,0,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbecae5a0e54931478c41862083102),(4,p 0xfbefb6cae520e4c831478c41852082902),(4,p 0xfbecaebaa4a0e44731458841842082102),(2,p 0xfb2baa99084063182108)] ?_
  decide +kernel

theorem step3220 : Forces 16 158 11 [1,3,9,10,8,0,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7df6572d072a498a1cc40c61863083182),(4,p 0x1f7df6d95ca41c99062873103186),(4,p 0x7df6575d5250722398a),(2,p 0x7d95d54c8420318c)] ?_
  decide +kernel

theorem step3221 : Forces 16 158 11 [1,3,9,0,8,10,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x7df7df6572d0714830941488e41872083902),(433,p 0x7df7df6572d0714830941478c41862083102),(123,p 0x7df7d96572d0714830941478c41862083102),(185,p 0x1f65755344841c2108),(494,p 0x7d95d54c84202108),(185,p 0x36caeaa64210)] ?_
  decide +kernel

theorem step3222 : Forces 16 158 11 [1,3,9,0,8,0,6,10,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x36caea9294863182108)] ?_
  decide +kernel

end Pure16L158

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2793 : Forces 14 118 8 [1,0,0,0,0,0,4,0,6,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49729072689e6962882),(2,p 0x36d94a49525072279a4922082),(2,p 0xd94a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13466 : Forces 14 118 10 [1,7,0,0,0,0,4,0,6,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step25722 : Forces 14 118 11 [1,7,9,0,0,0,4,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step25723 : Forces 14 118 11 [1,7,9,10,0,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step47635 : Forces 14 118 12 [1,7,9,0,10,0,4,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47636 : Forces 14 118 12 [1,7,9,11,10,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step86008 : Forces 14 118 13 [1,7,9,0,10,11,4,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86009 : Forces 14 118 13 [1,7,9,12,10,11,4,0,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86010 : Forces 14 118 13 [1,7,9,0,10,11,4,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86011 : Forces 14 118 13 [1,7,9,0,10,11,4,0,6,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab495290712830841478e41852082902),(833,p 0x1b356a1ab495290712830841478a41842082102)] ?_
  decide +kernel

theorem step86012 : Forces 14 118 13 [1,7,9,0,10,11,4,0,6,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47637 : Forces 14 118 12 [1,7,9,0,10,11,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step86008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86010⟩, True.intro⟩, step86011⟩, step86012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47638 : Forces 14 118 12 [1,7,9,0,10,0,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step47639 : Forces 14 118 12 [1,7,9,0,10,0,4,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47640 : Forces 14 118 12 [1,7,9,0,10,0,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25724 : Forces 14 118 11 [1,7,9,0,10,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47636⟩, True.intro⟩, step47637⟩, True.intro⟩, step47638⟩, True.intro⟩, step47639⟩, step47640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47641 : Forces 14 118 12 [1,7,9,0,0,10,4,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step47642 : Forces 14 118 12 [1,7,9,11,0,10,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step86013 : Forces 14 118 13 [1,7,9,0,11,10,4,0,6,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step86014 : Forces 14 118 13 [1,7,9,12,11,10,4,0,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86015 : Forces 14 118 13 [1,7,9,0,11,10,4,12,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86016 : Forces 14 118 13 [1,7,9,0,11,10,4,0,6,12,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab495290712830841478e41852082902),(833,p 0x1b356a1ab495290712830841478a41842082102)] ?_
  decide +kernel

theorem step86017 : Forces 14 118 13 [1,7,9,0,11,10,4,0,6,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47643 : Forces 14 118 12 [1,7,9,0,11,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step86013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86015⟩, True.intro⟩, step86016⟩, step86017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47644 : Forces 14 118 12 [1,7,9,0,0,10,4,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step47645 : Forces 14 118 12 [1,7,9,0,0,10,4,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47646 : Forces 14 118 12 [1,7,9,0,0,10,4,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25725 : Forces 14 118 11 [1,7,9,0,0,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47642⟩, step47643⟩, True.intro⟩, True.intro⟩, step47644⟩, True.intro⟩, step47645⟩, step47646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25726 : Forces 14 118 11 [1,7,9,0,0,0,4,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step25727 : Forces 14 118 11 [1,7,9,0,0,0,4,0,6,10,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step25728 : Forces 14 118 11 [1,7,9,0,0,0,4,0,6,0,10,2,3] [] Required := by
  refine priced 20 [(2,p 0x3662924c941c89e58a41842082102),(1,p 0xa94a49325071e5962106),(1,p 0x14a51321071e5922106),(3,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step13467 : Forces 14 118 10 [1,7,9,0,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25723⟩, step25724⟩, step25725⟩, True.intro⟩, step25726⟩, True.intro⟩, step25727⟩, step25728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25729 : Forces 14 118 11 [1,7,0,9,0,0,4,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25730 : Forces 14 118 11 [1,7,10,9,0,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step25731 : Forces 14 118 11 [1,7,0,9,10,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(847,p 0x6db35492a520e4c831439882c518828c2),(170,p 0x6db31492a4a0e4c831439882c518828c2),(169,p 0xd94a51325071e318a24318818c2),(170,p 0xd5ac890838731818c6)] ?_
  decide +kernel

theorem step47647 : Forces 14 118 12 [1,7,0,9,0,10,4,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47648 : Forces 14 118 12 [1,7,11,9,0,10,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step47649 : Forces 14 118 12 [1,7,0,9,11,10,4,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47650 : Forces 14 118 12 [1,7,0,9,0,10,4,11,6,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47651 : Forces 14 118 12 [1,7,0,9,0,10,4,0,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062239482c418820c2)] ?_
  decide +kernel

theorem step47652 : Forces 14 118 12 [1,7,0,9,0,10,4,0,6,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1b31492a4a0e25061e39482c418820c2),(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step25732 : Forces 14 118 11 [1,7,0,9,0,10,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47648⟩, True.intro⟩, step47649⟩, True.intro⟩, True.intro⟩, step47650⟩, True.intro⟩, step47651⟩, step47652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25733 : Forces 14 118 11 [1,7,0,9,0,0,4,10,6,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x6db354914a40a51c9a239482c518828c2),(1,p 0x6db314914a40a51c9a239482c418820c2),(1,p 0x6ca528796294824318818c2)] ?_
  decide +kernel

theorem step25734 : Forces 14 118 11 [1,7,0,9,0,0,4,0,6,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step47653 : Forces 14 118 12 [1,7,0,9,0,0,4,0,6,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step47654 : Forces 14 118 12 [1,7,11,9,0,0,4,0,6,0,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step47655 : Forces 14 118 12 [1,7,0,9,11,0,4,0,6,0,10,2,3] [] Required := by
  refine priced 9999 [(952,p 0x1b35492a520e4c831439882c518828c2),(477,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step47656 : Forces 14 118 12 [1,7,0,9,0,11,4,0,6,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step47657 : Forces 14 118 12 [1,7,0,9,0,0,4,11,6,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47658 : Forces 14 118 12 [1,7,0,9,0,0,4,0,6,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25735 : Forces 14 118 11 [1,7,0,9,0,0,4,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step47653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47654⟩, True.intro⟩, step47655⟩, step47656⟩, True.intro⟩, step47657⟩, True.intro⟩, step47658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13468 : Forces 14 118 10 [1,7,0,9,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25730⟩, True.intro⟩, step25731⟩, step25732⟩, True.intro⟩, step25733⟩, True.intro⟩, step25734⟩, step25735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13469 : Forces 14 118 10 [1,7,0,0,9,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0xdb66a9254a41c990628f2c518828c2),(385,p 0xdb252924c941c78e628b24318818c2),(384,p 0xdaa52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step25736 : Forces 14 118 11 [1,7,0,0,0,9,4,0,6,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step47659 : Forces 14 118 12 [1,7,10,0,0,9,4,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step47660 : Forces 14 118 12 [1,7,10,11,0,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(488,p 0x36d9aa49529071283111ca40c51852882942),(244,p 0xdb66a9254a41c4a0c3c72902946),(488,p 0x6d92949264a0e21061e2948),(243,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step47661 : Forces 14 118 12 [1,7,10,0,11,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa495290712830841478c41852082902),(834,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step47662 : Forces 14 118 12 [1,7,10,0,0,9,4,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step47663 : Forces 14 118 12 [1,7,10,0,0,9,4,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step47664 : Forces 14 118 12 [1,7,10,0,0,9,4,0,6,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25737 : Forces 14 118 11 [1,7,10,0,0,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47660⟩, step47661⟩, True.intro⟩, True.intro⟩, step47662⟩, True.intro⟩, step47663⟩, step47664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47665 : Forces 14 118 12 [1,7,0,10,0,9,4,0,6,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step47666 : Forces 14 118 12 [1,7,11,10,0,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(488,p 0x36d9aa49529071283111ca40c51852882942),(244,p 0xdb66a9254a41c4a0c3c72902946),(488,p 0x6d92949264a0e21061e2948),(243,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step47667 : Forces 14 118 12 [1,7,0,10,11,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step47668 : Forces 14 118 12 [1,7,0,10,0,9,4,11,6,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b6cc524529029472239482c418820c2),(1,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47669 : Forces 14 118 12 [1,7,0,10,0,9,4,0,6,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062239482c418820c2)] ?_
  decide +kernel

theorem step47670 : Forces 14 118 12 [1,7,0,10,0,9,4,0,6,0,11,2,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step25738 : Forces 14 118 11 [1,7,0,10,0,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step47665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47666⟩, True.intro⟩, step47667⟩, True.intro⟩, True.intro⟩, step47668⟩, True.intro⟩, step47669⟩, step47670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25739 : Forces 14 118 11 [1,7,0,0,10,9,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x6db35492a520e250612828f34518828c2),(277,p 0x6db35492a520e250610828f2c418820c2),(278,p 0x1b54a524990838b1c318818c2),(556,p 0x1b54a524890838b1c318818c2)] ?_
  decide +kernel

theorem step25740 : Forces 14 118 11 [1,7,0,0,0,9,4,10,6,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25741 : Forces 14 118 11 [1,7,0,0,0,9,4,0,6,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step25742 : Forces 14 118 11 [1,7,0,0,0,9,4,0,6,0,10,2,3] [] Required := by
  refine priced 9999 [(714,p 0x366a9254941c4a0c44f2c418820c2),(357,p 0x366a9254941c4a0c3cd24418820c2),(358,p 0xa52842103491c318818c2),(1428,p 0x842059218c6),(357,p 0x59218c6)] ?_
  decide +kernel

theorem step13470 : Forces 14 118 10 [1,7,0,0,0,9,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step25736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25737⟩, step25738⟩, step25739⟩, True.intro⟩, True.intro⟩, step25740⟩, True.intro⟩, step25741⟩, step25742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13471 : Forces 14 118 10 [1,7,0,0,0,0,4,9,6,0,0,2,3] [] Required := by
  refine priced 9998 [(513,p 0xdb66a92314814a39344f2c518828c2),(256,p 0xdb66292294814a39344f2c518828c2),(769,p 0x36a94a49134b24318818c2)] ?_
  decide +kernel

theorem step13472 : Forces 14 118 10 [1,7,0,0,0,0,4,0,6,9,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step25743 : Forces 14 118 11 [1,7,0,0,0,0,4,0,6,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step25744 : Forces 14 118 11 [1,7,10,0,0,0,4,0,6,0,9,2,3] [] Required := by
  refine priced 20 [(2,p 0x3662924c941c89e58a41842082102),(1,p 0xa94a49325071e5962106),(1,p 0x14a51321071e5922106),(3,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step25745 : Forces 14 118 11 [1,7,0,10,0,0,4,0,6,0,9,2,3] [] Required := by
  refine priced 10003 [(526,p 0x366a9254a41c9a239482c518828c2),(527,p 0x366a9254941c99e31482c418820c2),(1579,p 0x421034529418c6)] ?_
  decide +kernel

theorem step86018 : Forces 14 118 13 [1,7,0,0,10,0,4,0,6,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step132545 : Forces 14 118 14 [1,7,12,0,10,0,4,0,6,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step132546 : Forces 14 118 14 [1,7,12,13,10,0,4,0,6,0,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492a520e4c83143988),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step132547 : Forces 14 118 14 [1,7,12,0,10,13,4,0,6,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xc94a4932507162106),(1,p 0x2108)] ?_
  decide +kernel

theorem step132548 : Forces 14 118 14 [1,7,12,0,10,0,4,13,6,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step132549 : Forces 14 118 14 [1,7,12,0,10,0,4,0,6,13,9,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step86019 : Forces 14 118 13 [1,7,12,0,10,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step132545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132546⟩, True.intro⟩, step132547⟩, True.intro⟩, step132548⟩, True.intro⟩, step132549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86020 : Forces 14 118 13 [1,7,0,12,10,0,4,0,6,0,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492a520e4c831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step86021 : Forces 14 118 13 [1,7,0,0,10,12,4,0,6,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e250610828f2c418820c2),(1,p 0x21081218c6)] ?_
  decide +kernel

theorem step86022 : Forces 14 118 13 [1,7,0,0,10,0,4,12,6,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step86023 : Forces 14 118 13 [1,7,0,0,10,0,4,0,6,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47671 : Forces 14 118 12 [1,7,0,0,10,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step86018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86019⟩, step86020⟩, True.intro⟩, step86021⟩, True.intro⟩, step86022⟩, True.intro⟩, step86023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25746 : Forces 14 118 11 [1,7,0,0,10,0,4,0,6,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47671
  decide +kernel

theorem step25747 : Forces 14 118 11 [1,7,0,0,0,10,4,0,6,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25748 : Forces 14 118 11 [1,7,0,0,0,0,4,10,6,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step25749 : Forces 14 118 11 [1,7,0,0,0,0,4,0,6,10,9,2,3] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step13473 : Forces 14 118 10 [1,7,0,0,0,0,4,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step25743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25744⟩, step25745⟩, step25746⟩, step25747⟩, True.intro⟩, step25748⟩, True.intro⟩, step25749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6397 : Forces 14 118 9 [1,7,0,0,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step13466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13467⟩, step13468⟩, step13469⟩, step13470⟩, True.intro⟩, step13471⟩, True.intro⟩, step13472⟩, step13473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2794 : Forces 14 118 8 [1,7,0,0,0,0,4,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6397
  decide +kernel

theorem step2795 : Forces 14 118 8 [1,0,7,0,0,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x1b6cd524a94839344f1483162882),(834,p 0x1b54a524990838f34910830e1882)] ?_
  decide +kernel

theorem step2796 : Forces 14 118 8 [1,0,0,7,0,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(74,p 0x1b6cd524a9483934472906962882),(519,p 0x1b6cd524a9483934472905962882),(444,p 0x1b6cc524a9283933c72905922082),(148,p 0x1b54a52499283913452904922082),(74,p 0x6ca528992838f2c529048e1882),(74,p 0x6ca528992838f2c529048a1082),(74,p 0x6ca528990838f2c529048a1082)] ?_
  decide +kernel

theorem step2797 : Forces 14 118 8 [1,0,0,0,7,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x1b6cd524a94839320c51e5962882),(385,p 0x1b64a524992838f1cc51648e1882),(384,p 0x1b54a524992838f1cc51648e1882)] ?_
  decide +kernel

theorem step2798 : Forces 14 118 8 [1,0,0,0,0,7,4,0,6,0,0,2,3] [] Required := by
  refine priced 10001 [(317,p 0x1b6cd524a94838941889e6962882),(159,p 0x1b6cd524a94838941889e5922082),(476,p 0x1b6cd524a92838941879e5922082),(477,p 0x1b54a524992838841879648e1882),(476,p 0x38a1082)] ?_
  decide +kernel

theorem step2799 : Forces 14 118 8 [1,0,0,0,0,0,4,7,6,0,0,2,3] [] Required := by
  refine priced 10001 [(41,p 0x1b6cd5246a90354736baa9a64882),(163,p 0x1b6cd5246a9035472a9a26962882),(245,p 0x1b6cd5245a9029472689e6962882),(163,p 0x1b6cd5245a9029472689e5962882),(898,p 0x6d529492259648e1882)] ?_
  decide +kernel

theorem step2800 : Forces 14 118 8 [1,0,0,0,0,0,4,0,6,7,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b29072a99e6962882),(578,p 0x1b356a1ab49729072689e6962882),(144,p 0x1b356a1ab49729072689a6962882),(116,p 0x1b356a1ab4952507227964922082),(29,p 0x4a101cc61238e1882),(433,p 0x631838a1082)] ?_
  decide +kernel

theorem step2801 : Forces 14 118 8 [1,0,0,0,0,0,4,0,6,0,7,2,3] [] Required := by
  refine priced 10003 [(263,p 0xd9aa49925072699e6962882),(790,p 0xd9aa49525072679a5922082),(1579,p 0x21081a59238a1082)] ?_
  decide +kernel

theorem step1417 : Forces 14 118 7 [1,0,0,0,0,0,4,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step2793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2794⟩, step2795⟩, step2796⟩, step2797⟩, step2798⟩, True.intro⟩, step2799⟩, True.intro⟩, step2800⟩, step2801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2802 : Forces 14 118 8 [1,0,0,0,0,0,4,0,0,6,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d729072689e6962882),(2,p 0x366ad455525072279a4922082),(2,p 0x6ad64d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13474 : Forces 14 118 10 [1,7,0,0,0,0,4,0,0,6,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step25750 : Forces 14 118 11 [1,7,9,0,0,0,4,0,0,6,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step25751 : Forces 14 118 11 [1,7,9,10,0,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step47672 : Forces 14 118 12 [1,7,9,0,10,0,4,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47673 : Forces 14 118 12 [1,7,9,11,10,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 100 [(1,p 0x366ad46d929072a418a1cc40c61863083182),(1,p 0xd9ab51b5ca41ca9062873103186),(3,p 0xd9ab51b5ca41c99062873103186),(1,p 0xd9ab51b54a41c99062873103186),(1,p 0x6cd5a8daa520e4483143188),(1,p 0x6cd5a8baa520e4483143188),(4,p 0x366ad4555210722398a),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step86024 : Forces 14 118 13 [1,7,9,0,10,11,4,0,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86025 : Forces 14 118 13 [1,7,9,12,10,11,4,0,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86026 : Forces 14 118 13 [1,7,9,0,10,11,4,12,0,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86027 : Forces 14 118 13 [1,7,9,0,10,11,4,0,12,6,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab495290712830841478e41852082902),(833,p 0x1b356a1ab495290712830841478a41842082102)] ?_
  decide +kernel

theorem step86028 : Forces 14 118 13 [1,7,9,0,10,11,4,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47674 : Forces 14 118 12 [1,7,9,0,10,11,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step86024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86026⟩, step86027⟩, True.intro⟩, step86028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47675 : Forces 14 118 12 [1,7,9,0,10,0,4,11,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47676 : Forces 14 118 12 [1,7,9,0,10,0,4,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47677 : Forces 14 118 12 [1,7,9,0,10,0,4,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25752 : Forces 14 118 11 [1,7,9,0,10,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47673⟩, True.intro⟩, step47674⟩, True.intro⟩, step47675⟩, step47676⟩, True.intro⟩, step47677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47678 : Forces 14 118 12 [1,7,9,0,0,10,4,0,0,6,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step47679 : Forces 14 118 12 [1,7,9,11,0,10,4,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(476,p 0x366ad46d529071283111ca40c51852882942),(953,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step86029 : Forces 14 118 13 [1,7,9,0,11,10,4,0,0,6,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86030 : Forces 14 118 13 [1,7,9,12,11,10,4,0,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step86031 : Forces 14 118 13 [1,7,9,0,11,10,4,12,0,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86032 : Forces 14 118 13 [1,7,9,0,11,10,4,0,12,6,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab495290712830841478e41852082902),(833,p 0x1b356a1ab495290712830841478a41842082102)] ?_
  decide +kernel

theorem step86033 : Forces 14 118 13 [1,7,9,0,11,10,4,0,0,6,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47680 : Forces 14 118 12 [1,7,9,0,11,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step86029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86031⟩, step86032⟩, True.intro⟩, step86033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47681 : Forces 14 118 12 [1,7,9,0,0,10,4,11,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e25262268a41842082102),(834,p 0x1b356a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step47682 : Forces 14 118 12 [1,7,9,0,0,10,4,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step47683 : Forces 14 118 12 [1,7,9,0,0,10,4,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25753 : Forces 14 118 11 [1,7,9,0,0,10,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step47678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47679⟩, step47680⟩, True.intro⟩, True.intro⟩, step47681⟩, step47682⟩, True.intro⟩, step47683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25754 : Forces 14 118 11 [1,7,9,0,0,0,4,10,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step25755 : Forces 14 118 11 [1,7,9,0,0,0,4,0,10,6,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step25756 : Forces 14 118 11 [1,7,9,0,0,0,4,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step13475 : Forces 14 118 10 [1,7,9,0,0,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step25750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25751⟩, step25752⟩, step25753⟩, True.intro⟩, step25754⟩, step25755⟩, True.intro⟩, step25756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13476 : Forces 14 118 10 [1,7,0,9,0,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394834518828c2),(1,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step13477 : Forces 14 118 10 [1,7,0,0,9,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0xd9ab51b54a41c990628f2c518828c2),(435,p 0xd9ab51954a41c990628f2c518828c2),(434,p 0xd9ab5154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step13478 : Forces 14 118 10 [1,7,0,0,0,9,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f34518828c2),(333,p 0xd9ab51554941c420c3cb24418820c2),(333,p 0xd9ab5154c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step13479 : Forces 14 118 10 [1,7,0,0,0,0,4,9,0,6,0,2,3] [] Required := by
  refine priced 10002 [(357,p 0xd9ab519292814939344f2c518828c2),(357,p 0xd9ab519292814939344d2c418820c2),(357,p 0xd9ab51529281293913cd24418820c2),(358,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step13480 : Forces 14 118 10 [1,7,0,0,0,0,4,0,9,6,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step13481 : Forces 14 118 10 [1,7,0,0,0,0,4,0,0,6,9,2,3] [] Required := by
  refine priced 10001 [(376,p 0x36b94839344f2c518828c2),(422,p 0x32a94839344f2c518828c2),(94,p 0x2e99283913cd24418820c2),(235,p 0x2a99283913cb24418820c2),(141,p 0x2a99083913c91c318818c2),(47,p 0x26990838f3491c318818c2),(93,p 0x990840f2c91c318818c2),(47,p 0x94a4318c)] ?_
  decide +kernel

theorem step6398 : Forces 14 118 9 [1,7,0,0,0,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step13474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13475⟩, step13476⟩, step13477⟩, step13478⟩, True.intro⟩, step13479⟩, step13480⟩, True.intro⟩, step13481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2803 : Forces 14 118 8 [1,7,0,0,0,0,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6398
  decide +kernel

theorem step2804 : Forces 14 118 8 [1,0,7,0,0,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(336,p 0x1b356a36a94839544f1883162882),(252,p 0x1b356a36a94839344f1883162882),(168,p 0x1b356a2ea9483913cb1483122082),(252,p 0x1b356a2aa9283913cb1483122082),(337,p 0x1b356a2a99283913cb10830e1882),(84,p 0x14a50a1082)] ?_
  decide +kernel

theorem step2805 : Forces 14 118 8 [1,0,0,7,0,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b9483934472906962882),(1,p 0x1b356a2aa9283913c62904922082)] ?_
  decide +kernel

theorem step2806 : Forces 14 118 8 [1,0,0,0,7,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(175,p 0x1b356a36a94839320c51e6962882),(702,p 0x1b356a36a94839320c51e5962882),(176,p 0x1b356a2a992839120c51648e1882),(175,p 0x1b356a2a99083911cc51648e1882),(351,p 0x842038a1082),(175,p 0x38a1082)] ?_
  decide +kernel

theorem step2807 : Forces 14 118 8 [1,0,0,0,0,7,4,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(235,p 0x1b356a36a94838941889e6922082),(589,p 0x1b356a32a94838941889e6922082),(117,p 0x1b356a32a92838941889e6922082),(59,p 0x1b356a32a92838941879a4922082),(59,p 0x1b356a2aa92838841879a4922082),(59,p 0x1b356a2aa9283884187964922082),(176,p 0x1b356a2a890838841879648e1882),(706,p 0x38a1082)] ?_
  decide +kernel

theorem step2808 : Forces 14 118 8 [1,0,0,0,0,0,4,7,0,6,0,2,3] [] Required := by
  refine priced 9998 [(276,p 0x1b356a36625029272689e5962882),(304,p 0x1b356a2a525029272689a5922082),(55,p 0x1b356a2a525029272289a5922082),(166,p 0x1b356a2a525029272289a4922082),(55,p 0x1b356a2a525029272279a4922082),(304,p 0x1b356a2a525025272279a4922082),(55,p 0x1b356a2a52502527227964922082),(221,p 0x1b356a2a525025272279648e1882),(636,p 0x59238a1082)] ?_
  decide +kernel

theorem step2809 : Forces 14 118 8 [1,0,0,0,0,0,4,0,7,6,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b29072a99e6962882),(578,p 0x1b356a1ab49729072689e6962882),(144,p 0x1b356a1ab49729072689a6962882),(116,p 0x1b356a1ab4952507227964922082),(29,p 0x4a101cc61238e1882),(433,p 0x631838a1082)] ?_
  decide +kernel

theorem step2810 : Forces 14 118 8 [1,0,0,0,0,0,4,0,0,6,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d729072689e6962882),(2,p 0x55525072279a4922082),(2,p 0x4d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1418 : Forces 14 118 7 [1,0,0,0,0,0,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step2802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2803⟩, step2804⟩, step2805⟩, step2806⟩, step2807⟩, True.intro⟩, step2808⟩, step2809⟩, True.intro⟩, step2810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1419 : Forces 14 118 7 [1,0,0,0,0,0,4,0,0,0,6,2,3] [] Required := by
  refine priced 10001 [(229,p 0x1b6d729072689e5962882),(138,p 0x1b6d325072689e5922082),(138,p 0x1b65325072279e5922082),(458,p 0x1b65325072279a5922082),(184,p 0x1b55325072279648e1882),(321,p 0x1955325071e79648e1882),(780,p 0x4d121071a59238a1082),(91,p 0x14a50a1082)] ?_
  decide +kernel

theorem step1420 : Forces 14 118 7 [1,0,0,0,0,0,0,4,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0aa689e6962882),(2,p 0x6db54a4a09a279a4922082),(2,p 0x6d54c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6399 : Forces 14 118 9 [1,6,0,0,0,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x36db65a5055344f34518828c2),(2,p 0x36daa52504d13cd24418820c2),(2,p 0x36aa64a5044f3491c318818c2)] ?_
  decide +kernel

end Pure14L118

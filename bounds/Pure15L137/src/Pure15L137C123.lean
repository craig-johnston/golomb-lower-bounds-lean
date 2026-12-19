import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11709 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step21641 : Forces 15 137 13 [1,3,11,0,0,6,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21642 : Forces 15 137 13 [1,3,11,12,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step31003 : Forces 15 137 14 [1,3,11,0,12,6,0,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31004 : Forces 15 137 14 [1,3,11,13,12,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31005 : Forces 15 137 14 [1,3,11,0,12,6,13,9,10,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step31006 : Forces 15 137 14 [1,3,11,0,12,6,0,9,10,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31007 : Forces 15 137 14 [1,3,11,0,12,6,0,9,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step21643 : Forces 15 137 13 [1,3,11,0,12,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31004⟩, True.intro⟩, True.intro⟩, step31005⟩, True.intro⟩, True.intro⟩, step31006⟩, True.intro⟩, step31007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21644 : Forces 15 137 13 [1,3,11,0,0,6,12,9,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step21645 : Forces 15 137 13 [1,3,11,0,0,6,0,9,10,12,8,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21646 : Forces 15 137 13 [1,3,11,0,0,6,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11710 : Forces 15 137 12 [1,3,11,0,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21642⟩, step21643⟩, True.intro⟩, step21644⟩, True.intro⟩, True.intro⟩, step21645⟩, True.intro⟩, step21646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11711 : Forces 15 137 12 [1,3,0,11,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step21647 : Forces 15 137 13 [1,3,0,0,11,6,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step31008 : Forces 15 137 14 [1,3,12,0,11,6,0,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step31009 : Forces 15 137 14 [1,3,12,13,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step31010 : Forces 15 137 14 [1,3,12,0,11,6,13,9,10,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step31011 : Forces 15 137 14 [1,3,12,0,11,6,0,9,10,13,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31012 : Forces 15 137 14 [1,3,12,0,11,6,0,9,10,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step21648 : Forces 15 137 13 [1,3,12,0,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31009⟩, True.intro⟩, True.intro⟩, step31010⟩, True.intro⟩, True.intro⟩, step31011⟩, True.intro⟩, step31012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21649 : Forces 15 137 13 [1,3,0,12,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21650 : Forces 15 137 13 [1,3,0,0,11,6,12,9,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21651 : Forces 15 137 13 [1,3,0,0,11,6,0,9,10,12,8,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21652 : Forces 15 137 13 [1,3,0,0,11,6,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11712 : Forces 15 137 12 [1,3,0,0,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21648⟩, step21649⟩, True.intro⟩, True.intro⟩, step21650⟩, True.intro⟩, True.intro⟩, step21651⟩, True.intro⟩, step21652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11713 : Forces 15 137 12 [1,3,0,0,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11714 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step11715 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step5175 : Forces 15 137 11 [1,3,0,0,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11710⟩, step11711⟩, step11712⟩, True.intro⟩, step11713⟩, True.intro⟩, True.intro⟩, step11714⟩, True.intro⟩, step11715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11716 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d282a49cc44f34518828c2),(2,p 0xe9cc59729282641cc3cd24418820c2),(2,p 0x1cc61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step21653 : Forces 15 137 13 [1,3,11,0,0,6,0,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21654 : Forces 15 137 13 [1,3,11,12,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0a9473111ca40c51862883142),(1,p 0x74e62cb94941120e61a2948)] ?_
  decide +kernel

theorem step21655 : Forces 15 137 13 [1,3,11,0,12,6,0,9,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step21656 : Forces 15 137 13 [1,3,11,0,0,6,12,9,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step21657 : Forces 15 137 13 [1,3,11,0,0,6,0,9,12,10,8,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21658 : Forces 15 137 13 [1,3,11,0,0,6,0,9,0,10,8,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step11717 : Forces 15 137 12 [1,3,11,0,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step21653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21654⟩, step21655⟩, True.intro⟩, step21656⟩, True.intro⟩, step21657⟩, True.intro⟩, True.intro⟩, step21658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11718 : Forces 15 137 12 [1,3,0,11,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step21659 : Forces 15 137 13 [1,3,0,0,11,6,0,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step31013 : Forces 15 137 14 [1,3,12,0,11,6,0,9,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step31014 : Forces 15 137 14 [1,3,12,13,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step36316 : Forces 15 137 15 [1,3,12,0,11,6,13,9,0,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step36317 : Forces 15 137 15 [1,3,12,14,11,6,13,9,0,10,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step36318 : Forces 15 137 15 [1,3,12,0,11,6,13,9,14,10,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step36319 : Forces 15 137 15 [1,3,12,0,11,6,13,9,0,10,8,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step31015 : Forces 15 137 14 [1,3,12,0,11,6,13,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step36316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36318⟩, True.intro⟩, True.intro⟩, step36319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31016 : Forces 15 137 14 [1,3,12,0,11,6,0,9,13,10,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step31017 : Forces 15 137 14 [1,3,12,0,11,6,0,9,0,10,8,13,5,2] [] Required := by
  refine collision 9 11 11 13 18 ?_
  decide +kernel

theorem step21660 : Forces 15 137 13 [1,3,12,0,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step31013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31014⟩, True.intro⟩, True.intro⟩, step31015⟩, True.intro⟩, step31016⟩, True.intro⟩, True.intro⟩, step31017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21661 : Forces 15 137 13 [1,3,0,12,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step21662 : Forces 15 137 13 [1,3,0,0,11,6,12,9,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step21663 : Forces 15 137 13 [1,3,0,0,11,6,0,9,12,10,8,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21664 : Forces 15 137 13 [1,3,0,0,11,6,0,9,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11719 : Forces 15 137 12 [1,3,0,0,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step21659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21660⟩, step21661⟩, True.intro⟩, True.intro⟩, step21662⟩, True.intro⟩, step21663⟩, True.intro⟩, True.intro⟩, step21664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21665 : Forces 15 137 13 [1,3,0,0,0,6,11,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step31018 : Forces 15 137 14 [1,3,12,0,0,6,11,9,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step31019 : Forces 15 137 14 [1,3,12,13,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x3a7316398a325a502d271493111ca40c51862883142),(555,p 0x3a7316358a2e525025271e3148)] ?_
  decide +kernel

theorem step31020 : Forces 15 137 14 [1,3,12,0,13,6,11,9,0,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step31021 : Forces 15 137 14 [1,3,12,0,0,6,11,9,13,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step31022 : Forces 15 137 14 [1,3,12,0,0,6,11,9,0,10,8,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step21666 : Forces 15 137 13 [1,3,12,0,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step31018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31019⟩, step31020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31021⟩, True.intro⟩, True.intro⟩, step31022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21667 : Forces 15 137 13 [1,3,0,12,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21668 : Forces 15 137 13 [1,3,0,0,12,6,11,9,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step21669 : Forces 15 137 13 [1,3,0,0,0,6,11,9,12,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e628631244f34518828c2),(2,p 0x3a73163cd24418820c2),(2,p 0x73183491c318818c2)] ?_
  decide +kernel

theorem step21670 : Forces 15 137 13 [1,3,0,0,0,6,11,9,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11720 : Forces 15 137 12 [1,3,0,0,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step21665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21666⟩, step21667⟩, step21668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21669⟩, True.intro⟩, True.intro⟩, step21670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11721 : Forces 15 137 12 [1,3,0,0,0,6,0,9,11,10,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11722 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,10,8,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step5176 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step11716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11717⟩, step11718⟩, step11719⟩, True.intro⟩, step11720⟩, True.intro⟩, step11721⟩, True.intro⟩, True.intro⟩, step11722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5177 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,0,8,10,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure15L137

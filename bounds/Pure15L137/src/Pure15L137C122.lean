import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5162 : Forces 15 137 11 [1,3,0,0,0,6,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c4a0c44f34518828c2),(2,p 0x3a73165d754941c420c3cd24418820c2),(2,p 0x398c2aaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5163 : Forces 15 137 11 [1,3,10,0,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2eba6420e21061e58841842082102),(1428,p 0x63185532108162108),(1429,p 0x5532108162108),(1428,p 0x154c8420294a)] ?_
  decide +kernel

theorem step5164 : Forces 15 137 11 [1,3,0,10,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d398b3aeae5a0e29062641483c718838c2),(3,p 0x1d398b32baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step5165 : Forces 15 137 11 [1,3,0,0,10,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 9998 [(424,p 0x1d398b3aeae5a0e29061282913c718838c2),(121,p 0x1d398b3aeae5a0e290612829134618830c2),(546,p 0xe9cc597553210710830b1c318818c2),(182,p 0xc630aa642101c318818c2)] ?_
  decide +kernel

theorem step11667 : Forces 15 137 12 [1,3,0,0,0,6,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step11668 : Forces 15 137 12 [1,3,11,0,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11669 : Forces 15 137 12 [1,3,0,11,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d5cb4a0524e252622394834518828c2),(1,p 0xe9cc5995ca4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step11670 : Forces 15 137 12 [1,3,0,0,11,6,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0xe9cc59d74c4a05a4e2d261492913c718838c2),(286,p 0xe9cc59d5cb4a0524e292612929134618830c2),(667,p 0x3a7316657292812938d24418820c2),(381,p 0x1d318b2ea9294091c318818c2)] ?_
  decide +kernel

theorem step11671 : Forces 15 137 12 [1,3,0,0,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11672 : Forces 15 137 12 [1,3,0,0,0,6,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11673 : Forces 15 137 12 [1,3,0,0,0,6,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step5166 : Forces 15 137 11 [1,3,0,0,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11668⟩, step11669⟩, step11670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11671⟩, step11672⟩, True.intro⟩, step11673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11674 : Forces 15 137 12 [1,3,0,0,0,6,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step11675 : Forces 15 137 12 [1,3,11,0,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11676 : Forces 15 137 12 [1,3,0,11,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21581 : Forces 15 137 13 [1,3,0,0,11,6,9,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step21582 : Forces 15 137 13 [1,3,12,0,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21583 : Forces 15 137 13 [1,3,0,12,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step21584 : Forces 15 137 13 [1,3,0,0,11,6,9,12,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21585 : Forces 15 137 13 [1,3,0,0,11,6,9,0,10,12,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892e520e290612828f34618830c2),(370,p 0xe63099083891c318818c2)] ?_
  decide +kernel

theorem step21586 : Forces 15 137 13 [1,3,0,0,11,6,9,0,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11677 : Forces 15 137 12 [1,3,0,0,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21582⟩, step21583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21584⟩, True.intro⟩, step21585⟩, True.intro⟩, step21586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11678 : Forces 15 137 12 [1,3,0,0,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11679 : Forces 15 137 12 [1,3,0,0,0,6,9,0,10,11,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11680 : Forces 15 137 12 [1,3,0,0,0,6,9,0,10,0,8,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5167 : Forces 15 137 11 [1,3,0,0,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11675⟩, step11676⟩, step11677⟩, True.intro⟩, True.intro⟩, step11678⟩, True.intro⟩, step11679⟩, True.intro⟩, step11680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11681 : Forces 15 137 12 [1,3,0,0,0,6,9,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step11682 : Forces 15 137 12 [1,3,11,0,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11683 : Forces 15 137 12 [1,3,0,11,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0xe9cc58e628eae5a0e29062241483c718838c2),(193,p 0xe9cc58e628eae5a0e29062241483c618830c2),(769,p 0xe9cc58c628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step11684 : Forces 15 137 12 [1,3,0,0,11,6,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 10001 [(430,p 0xe9cc58e628eae5a0e29061282913c618830c2),(215,p 0xe9cc58e628bae520e250610828f34518828c2),(108,p 0xe9cc58e628baa4a0e210610828d24418820c2),(430,p 0x1d318b2a89083891c318818c2),(107,p 0x358c2689083891c318818c2)] ?_
  decide +kernel

theorem step21587 : Forces 15 137 13 [1,3,0,0,0,6,9,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21588 : Forces 15 137 13 [1,3,12,0,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step21589 : Forces 15 137 13 [1,3,0,12,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21590 : Forces 15 137 13 [1,3,0,0,12,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step21591 : Forces 15 137 13 [1,3,0,0,0,6,9,11,12,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e628631244f34518828c2),(2,p 0x3a73163cd24418820c2),(2,p 0x73183491c318818c2)] ?_
  decide +kernel

theorem step21592 : Forces 15 137 13 [1,3,0,0,0,6,9,11,0,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step11685 : Forces 15 137 12 [1,3,0,0,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step21587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21588⟩, step21589⟩, step21590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21591⟩, True.intro⟩, True.intro⟩, step21592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11686 : Forces 15 137 12 [1,3,0,0,0,6,9,0,11,10,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11687 : Forces 15 137 12 [1,3,0,0,0,6,9,0,0,10,8,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step5168 : Forces 15 137 11 [1,3,0,0,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step11681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11682⟩, step11683⟩, step11684⟩, True.intro⟩, True.intro⟩, step11685⟩, step11686⟩, True.intro⟩, True.intro⟩, step11687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5169 : Forces 15 137 11 [1,3,0,0,0,6,9,0,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2359 : Forces 15 137 10 [1,3,0,0,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5163⟩, step5164⟩, step5165⟩, True.intro⟩, True.intro⟩, step5166⟩, step5167⟩, step5168⟩, True.intro⟩, step5169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5170 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11688 : Forces 15 137 12 [1,3,10,0,0,6,0,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step11689 : Forces 15 137 12 [1,3,10,11,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d5cb4a0992731118a40c51862883142),(4,p 0x1d398b2eb94941320e61e3148),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step21593 : Forces 15 137 13 [1,3,10,0,11,6,0,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step21594 : Forces 15 137 13 [1,3,10,12,11,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step21595 : Forces 15 137 13 [1,3,10,0,11,6,12,9,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step39118 : Forces 15 137 16 [1,3,10,0,11,6,0,9,12,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39119 : Forces 15 137 16 [1,3,10,15,11,6,0,9,12,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step39120 : Forces 15 137 16 [1,3,10,0,11,6,15,9,12,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39121 : Forces 15 137 16 [1,3,10,0,11,6,0,9,12,15,8,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x1d398b1cc50c624a92730939478c41862083102),(435,p 0xe9cc58e628992730839468c41852082902),(1739,p 0xc63039ce)] ?_
  decide +kernel

theorem step39122 : Forces 15 137 16 [1,3,10,0,11,6,0,9,12,0,8,15,5,2] [] Required := by
  refine priced 9999 [(714,p 0xe98a48b520992730839468c41862083102),(1429,p 0x5a944473982108)] ?_
  decide +kernel

theorem step36312 : Forces 15 137 15 [1,3,10,0,11,6,0,9,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39119⟩, True.intro⟩, True.intro⟩, step39120⟩, True.intro⟩, True.intro⟩, step39121⟩, True.intro⟩, step39122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30984 : Forces 15 137 14 [1,3,10,0,11,6,0,9,12,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36312
  decide +kernel

theorem step21596 : Forces 15 137 13 [1,3,10,0,11,6,0,9,12,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30984
  decide +kernel

theorem step21597 : Forces 15 137 13 [1,3,10,0,11,6,0,9,0,12,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62c731464b4a0a92730839478c41862083102),(2308,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step21598 : Forces 15 137 13 [1,3,10,0,11,6,0,9,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11690 : Forces 15 137 12 [1,3,10,0,11,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21594⟩, True.intro⟩, True.intro⟩, step21595⟩, True.intro⟩, step21596⟩, step21597⟩, True.intro⟩, step21598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21599 : Forces 15 137 13 [1,3,10,0,0,6,11,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step21600 : Forces 15 137 13 [1,3,10,12,0,6,11,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step21601 : Forces 15 137 13 [1,3,10,0,12,6,11,9,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step21602 : Forces 15 137 13 [1,3,10,0,0,6,11,9,12,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step21603 : Forces 15 137 13 [1,3,10,0,0,6,11,9,0,12,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step21604 : Forces 15 137 13 [1,3,10,0,0,6,11,9,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11691 : Forces 15 137 12 [1,3,10,0,0,6,11,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21600⟩, step21601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21602⟩, step21603⟩, True.intro⟩, step21604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21605 : Forces 15 137 13 [1,3,10,0,0,6,0,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step21606 : Forces 15 137 13 [1,3,10,12,0,6,0,9,11,0,8,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step39123 : Forces 15 137 16 [1,3,10,0,12,6,0,9,11,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39124 : Forces 15 137 16 [1,3,10,15,12,6,0,9,11,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40862 : Forces 15 137 17 [1,3,10,0,12,6,15,9,11,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40863 : Forces 15 137 17 [1,3,10,16,12,6,15,9,11,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step40864 : Forces 15 137 17 [1,3,10,0,12,6,15,9,11,16,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step40865 : Forces 15 137 17 [1,3,10,0,12,6,15,9,11,0,8,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39125 : Forces 15 137 16 [1,3,10,0,12,6,15,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step40862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40864⟩, True.intro⟩, step40865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40866 : Forces 15 137 17 [1,3,10,0,12,6,0,9,11,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40867 : Forces 15 137 17 [1,3,10,16,12,6,0,9,11,15,8,0,5,2] [] Required := by
  refine collision 3 6 8 11 34 ?_
  decide +kernel

theorem step40868 : Forces 15 137 17 [1,3,10,0,12,6,16,9,11,15,8,0,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step40869 : Forces 15 137 17 [1,3,10,0,12,6,0,9,11,15,8,16,5,2] [] Required := by
  refine collision 9 11 11 14 23 ?_
  decide +kernel

theorem step39126 : Forces 15 137 16 [1,3,10,0,12,6,0,9,11,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step40866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40867⟩, True.intro⟩, True.intro⟩, step40868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39127 : Forces 15 137 16 [1,3,10,0,12,6,0,9,11,0,8,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36313 : Forces 15 137 15 [1,3,10,0,12,6,0,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39124⟩, True.intro⟩, True.intro⟩, step39125⟩, True.intro⟩, True.intro⟩, step39126⟩, True.intro⟩, step39127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30985 : Forces 15 137 14 [1,3,10,0,12,6,0,9,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36313
  decide +kernel

theorem step21607 : Forces 15 137 13 [1,3,10,0,12,6,0,9,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30985
  decide +kernel

theorem step21608 : Forces 15 137 13 [1,3,10,0,0,6,12,9,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step21609 : Forces 15 137 13 [1,3,10,0,0,6,0,9,11,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21610 : Forces 15 137 13 [1,3,10,0,0,6,0,9,11,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11692 : Forces 15 137 12 [1,3,10,0,0,6,0,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21606⟩, step21607⟩, True.intro⟩, step21608⟩, True.intro⟩, True.intro⟩, step21609⟩, True.intro⟩, step21610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21611 : Forces 15 137 13 [1,3,10,0,0,6,0,9,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21612 : Forces 15 137 13 [1,3,10,12,0,6,0,9,0,11,8,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step21613 : Forces 15 137 13 [1,3,10,0,12,6,0,9,0,11,8,0,5,2] [] Required := by
  refine priced 10002 [(968,p 0x74e62c73145cb4a0992730839468c41852082902),(322,p 0x1d318b2a4a504473982108),(1291,p 0x94a439ce)] ?_
  decide +kernel

theorem step39128 : Forces 15 137 16 [1,3,10,0,0,6,12,9,0,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step40870 : Forces 15 137 17 [1,3,10,15,0,6,12,9,0,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a325a5029271293111ca40c51852882942),(2,p 0x1d398b2e525025271e3148),(2,p 0x73185494a0314a)] ?_
  decide +kernel

theorem step40871 : Forces 15 137 17 [1,3,10,15,16,6,12,9,0,11,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c),(2,p 0x3a73165ca4a04a4e),(2,p 0x398c2a4a50)] ?_
  decide +kernel

theorem step40872 : Forces 15 137 17 [1,3,10,15,0,6,12,9,16,11,8,0,5,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step40873 : Forces 15 137 17 [1,3,10,15,0,6,12,9,0,11,8,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39129 : Forces 15 137 16 [1,3,10,15,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step40870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40872⟩, True.intro⟩, True.intro⟩, step40873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39130 : Forces 15 137 16 [1,3,10,0,15,6,12,9,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step40874 : Forces 15 137 17 [1,3,10,0,0,6,12,9,15,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step40875 : Forces 15 137 17 [1,3,10,16,0,6,12,9,15,11,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step40876 : Forces 15 137 17 [1,3,10,0,16,6,12,9,15,11,8,0,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step40877 : Forces 15 137 17 [1,3,10,0,0,6,12,9,15,11,8,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step39131 : Forces 15 137 16 [1,3,10,0,0,6,12,9,15,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step40874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40875⟩, step40876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39132 : Forces 15 137 16 [1,3,10,0,0,6,12,9,0,11,8,15,5,2] [] Required := by
  refine priced 10001 [(417,p 0x5cb4a04a4e25262268c41852082902),(833,p 0x1729281e68841842082102),(833,p 0x1525281a2108)] ?_
  decide +kernel

theorem step36314 : Forces 15 137 15 [1,3,10,0,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step39128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39129⟩, step39130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39131⟩, True.intro⟩, True.intro⟩, step39132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30986 : Forces 15 137 14 [1,3,10,0,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36314
  decide +kernel

theorem step21614 : Forces 15 137 13 [1,3,10,0,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30986
  decide +kernel

theorem step39133 : Forces 15 137 16 [1,3,10,0,0,6,0,9,12,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step39134 : Forces 15 137 16 [1,3,10,15,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine priced 10005 [(426,p 0x1d398b1cc50c624a9473111ca40c51862883142),(638,p 0x3a7316318a2649cc3c62902946),(213,p 0xe9cc59120e61a2948)] ?_
  decide +kernel

theorem step39135 : Forces 15 137 16 [1,3,10,0,15,6,0,9,12,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39136 : Forces 15 137 16 [1,3,10,0,0,6,15,9,12,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39137 : Forces 15 137 16 [1,3,10,0,0,6,0,9,12,11,8,15,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step36315 : Forces 15 137 15 [1,3,10,0,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step39133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39134⟩, step39135⟩, True.intro⟩, step39136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30987 : Forces 15 137 14 [1,3,10,0,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36315
  decide +kernel

theorem step21615 : Forces 15 137 13 [1,3,10,0,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30987
  decide +kernel

theorem step21616 : Forces 15 137 13 [1,3,10,0,0,6,0,9,0,11,8,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11693 : Forces 15 137 12 [1,3,10,0,0,6,0,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step21611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21612⟩, step21613⟩, True.intro⟩, step21614⟩, True.intro⟩, step21615⟩, True.intro⟩, True.intro⟩, step21616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11694 : Forces 15 137 12 [1,3,10,0,0,6,0,9,0,0,8,11,5,2] [] Required := by
  refine priced 10000 [(294,p 0x36b94941120e61e68841842082102),(588,p 0x32a92941120e61e68841842082102),(294,p 0x32a92941120e61a68841842082102),(1471,p 0x2aa9294111ce61a2108),(1471,p 0x152529162108)] ?_
  decide +kernel

theorem step5171 : Forces 15 137 11 [1,3,10,0,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11689⟩, step11690⟩, True.intro⟩, step11691⟩, True.intro⟩, step11692⟩, step11693⟩, True.intro⟩, step11694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5172 : Forces 15 137 11 [1,3,0,10,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b3ae98941728e626414834618830c2),(1,p 0x1d398b3ac96941524e622394834618830c2),(2,p 0x1d398b3ab96941524e622394834518828c2),(3,p 0x1d398b32b94941320e61e314824418820c2),(3,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step11695 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21617 : Forces 15 137 13 [1,3,11,0,10,6,0,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step21618 : Forces 15 137 13 [1,3,11,12,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step21619 : Forces 15 137 13 [1,3,11,0,10,6,12,9,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62ceae5a50292712930949478c41862083102),(715,p 0xe98c5975494a02108),(714,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step30988 : Forces 15 137 14 [1,3,11,0,10,6,0,9,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30989 : Forces 15 137 14 [1,3,11,13,10,6,0,9,12,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30990 : Forces 15 137 14 [1,3,11,0,10,6,13,9,12,0,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d314916a40a51c78c41862083102),(1539,p 0xc6305294),(769,p 0x6318)] ?_
  decide +kernel

theorem step30991 : Forces 15 137 14 [1,3,11,0,10,6,0,9,12,13,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30992 : Forces 15 137 14 [1,3,11,0,10,6,0,9,12,0,8,13,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step21620 : Forces 15 137 13 [1,3,11,0,10,6,0,9,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step30988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30989⟩, True.intro⟩, True.intro⟩, step30990⟩, True.intro⟩, True.intro⟩, step30991⟩, True.intro⟩, step30992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21621 : Forces 15 137 13 [1,3,11,0,10,6,0,9,0,12,8,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62c731464b4a0a92730839478c41862083102),(2308,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step21622 : Forces 15 137 13 [1,3,11,0,10,6,0,9,0,0,8,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2ea9294111ce6162106)] ?_
  decide +kernel

theorem step11696 : Forces 15 137 12 [1,3,11,0,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21618⟩, True.intro⟩, True.intro⟩, step21619⟩, True.intro⟩, step21620⟩, step21621⟩, True.intro⟩, step21622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11697 : Forces 15 137 12 [1,3,0,11,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d64b4a0a92730939441c834618830c2),(313,p 0xe9cc59d64b4a0a92730839439c834518828c2),(312,p 0xe9cc59d5cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11698 : Forces 15 137 12 [1,3,0,0,10,6,11,9,0,0,8,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xe9cc59d64b4a05a4e292612929134618830c2),(128,p 0xe9cc59d64b4a0524e292612929134618830c2),(256,p 0x1d398b2ea92940b1c318818c2),(513,p 0x1d318b2e99294091c318818c2)] ?_
  decide +kernel

theorem step21623 : Forces 15 137 13 [1,3,0,0,10,6,0,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21624 : Forces 15 137 13 [1,3,12,0,10,6,0,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21625 : Forces 15 137 13 [1,3,0,12,10,6,0,9,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step21626 : Forces 15 137 13 [1,3,0,0,10,6,12,9,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3a731674e5245a902d4714a30f34618830c2),(322,p 0xe9cc5992d4914a40d24418820c2),(645,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step21627 : Forces 15 137 13 [1,3,0,0,10,6,0,9,11,12,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21628 : Forces 15 137 13 [1,3,0,0,10,6,0,9,11,0,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11699 : Forces 15 137 12 [1,3,0,0,10,6,0,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21624⟩, step21625⟩, True.intro⟩, True.intro⟩, step21626⟩, True.intro⟩, True.intro⟩, step21627⟩, True.intro⟩, step21628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21629 : Forces 15 137 13 [1,3,0,0,10,6,0,9,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21630 : Forces 15 137 13 [1,3,12,0,10,6,0,9,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21631 : Forces 15 137 13 [1,3,0,12,10,6,0,9,0,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30993 : Forces 15 137 14 [1,3,0,0,10,6,12,9,0,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a7316398a325a50292712930f34518828c2),(2,p 0xe9cc597292812938d24418820c2),(2,p 0xe630a9294091c318818c2)] ?_
  decide +kernel

theorem step30994 : Forces 15 137 14 [1,3,13,0,10,6,12,9,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step30995 : Forces 15 137 14 [1,3,0,13,10,6,12,9,0,11,8,0,5,2] [] Required := by
  refine priced 10000 [(75,p 0x1d398b1cc51d2d2814938a4984a4a3c618830c2),(18,p 0x1d398b1cc5192d2814938a4984a4a34618830c2),(75,p 0x1d398b1cc5192d281493894984a4a34618830c2),(38,p 0x1d398b1cc5192d281493894984a4a34518828c2),(542,p 0xe9cc58e628c96940a49c4a4c34518828c2),(74,p 0xe9cc58e628c96940949c4a4c34518828c2),(38,p 0x74e62cb92940949c4a4c24318818c2),(37,p 0x1d318b2a4a501c318818c2),(262,p 0x398c2a4a501c318818c2),(37,p 0x398c264a501c318818c2),(150,p 0x1ac6094a418c6),(56,p 0x18c6094a418c6)] ?_
  decide +kernel

theorem step30996 : Forces 15 137 14 [1,3,0,0,10,6,12,9,13,11,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step30997 : Forces 15 137 14 [1,3,0,0,10,6,12,9,0,11,8,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step21632 : Forces 15 137 13 [1,3,0,0,10,6,12,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step30993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30994⟩, step30995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30996⟩, True.intro⟩, True.intro⟩, step30997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21633 : Forces 15 137 13 [1,3,0,0,10,6,0,9,12,11,8,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21634 : Forces 15 137 13 [1,3,0,0,10,6,0,9,0,11,8,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11700 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step21629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21630⟩, step21631⟩, True.intro⟩, True.intro⟩, step21632⟩, True.intro⟩, step21633⟩, True.intro⟩, True.intro⟩, step21634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11701 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step5173 : Forces 15 137 11 [1,3,0,0,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11696⟩, step11697⟩, True.intro⟩, True.intro⟩, step11698⟩, True.intro⟩, step11699⟩, step11700⟩, True.intro⟩, step11701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11702 : Forces 15 137 12 [1,3,0,0,0,6,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step21635 : Forces 15 137 13 [1,3,11,0,0,6,10,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step21636 : Forces 15 137 13 [1,3,11,12,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 4998 [(128,p 0x74e62ceae5a50292712931120a40c51862883142),(641,p 0x74e62cbae525025271e3148)] ?_
  decide +kernel

theorem step21637 : Forces 15 137 13 [1,3,11,0,12,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62ceae5a50292712930949478c41862083102),(715,p 0xe98c5975494a02108),(714,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step21638 : Forces 15 137 13 [1,3,11,0,0,6,10,9,12,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step30998 : Forces 15 137 14 [1,3,11,0,0,6,10,9,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30999 : Forces 15 137 14 [1,3,11,13,0,6,10,9,0,12,8,0,5,2] [] Required := by
  refine priced 10003 [(444,p 0x3a7316398a325a502d271493111ca40c51862883142),(223,p 0x3a7316398a2e5a5029271293111ca40c51852882942),(889,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step31000 : Forces 15 137 14 [1,3,11,0,13,6,10,9,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31001 : Forces 15 137 14 [1,3,11,0,0,6,10,9,13,12,8,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step31002 : Forces 15 137 14 [1,3,11,0,0,6,10,9,0,12,8,13,5,2] [] Required := by
  refine collision 9 11 11 14 20 ?_
  decide +kernel

theorem step21639 : Forces 15 137 13 [1,3,11,0,0,6,10,9,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step30998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30999⟩, step31000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31001⟩, True.intro⟩, True.intro⟩, step31002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21640 : Forces 15 137 13 [1,3,11,0,0,6,10,9,0,0,8,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11703 : Forces 15 137 12 [1,3,11,0,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step21635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21636⟩, step21637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21638⟩, step21639⟩, True.intro⟩, step21640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11704 : Forces 15 137 12 [1,3,0,11,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d5cb4a0524e252622394834518828c2),(1,p 0xe9cc5995ca4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step11705 : Forces 15 137 12 [1,3,0,0,11,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xe9cc59d64b4a05a4e292612929134618830c2),(128,p 0xe9cc59d64b4a0524e292612929134618830c2),(256,p 0x1d398b2ea92940b1c318818c2),(513,p 0x1d318b2e99294091c318818c2)] ?_
  decide +kernel

theorem step11706 : Forces 15 137 12 [1,3,0,0,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11707 : Forces 15 137 12 [1,3,0,0,0,6,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11708 : Forces 15 137 12 [1,3,0,0,0,6,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5174 : Forces 15 137 11 [1,3,0,0,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step11702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11703⟩, step11704⟩, step11705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11706⟩, step11707⟩, True.intro⟩, step11708⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137

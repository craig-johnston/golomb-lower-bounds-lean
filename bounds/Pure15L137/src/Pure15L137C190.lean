import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5978 : Forces 15 137 11 [1,3,0,0,9,0,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step5979 : Forces 15 137 11 [1,3,10,0,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step13809 : Forces 15 137 12 [1,3,0,10,9,0,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step13810 : Forces 15 137 12 [1,3,11,10,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13811 : Forces 15 137 12 [1,3,0,10,9,11,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13812 : Forces 15 137 12 [1,3,0,10,9,0,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step13813 : Forces 15 137 12 [1,3,0,10,9,0,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0xeba72d4396918b417549314418834618830c2),(156,p 0xeba72d4316916b4154c8314398834518828c2),(312,p 0xeba72d42d6916b4154c831439882c518828c2),(469,p 0x74b5ac89a318a24318818c2)] ?_
  decide +kernel

theorem step13814 : Forces 15 137 12 [1,3,0,10,9,0,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24646 : Forces 15 137 13 [1,3,0,10,9,0,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step24647 : Forces 15 137 13 [1,3,12,10,9,0,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24648 : Forces 15 137 13 [1,3,0,10,9,12,0,8,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step32730 : Forces 15 137 14 [1,3,0,10,9,0,12,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32731 : Forces 15 137 14 [1,3,13,10,9,0,12,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32732 : Forces 15 137 14 [1,3,0,10,9,13,12,8,6,0,0,11,5,2] [] Required := by
  refine priced 9999 [(333,p 0x75d394918a40b51c528c34618830c2),(667,p 0x3ac96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step32733 : Forces 15 137 14 [1,3,0,10,9,0,12,8,6,13,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step32734 : Forces 15 137 14 [1,3,0,10,9,0,12,8,6,0,13,11,5,2] [] Required := by
  refine priced 16 [(1,p 0xe98a48b520528e4c931439882c518828c2),(1,p 0x5cb524529044731431882c418820c2)] ?_
  decide +kernel

theorem step24649 : Forces 15 137 13 [1,3,0,10,9,0,12,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step32730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32731⟩, True.intro⟩, True.intro⟩, step32732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32733⟩, step32734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24650 : Forces 15 137 13 [1,3,0,10,9,0,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step32735 : Forces 15 137 14 [1,3,0,10,9,0,0,8,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a4154c8314398834518828c2),(2,p 0x172d4914a413447314318824418820c2),(2,p 0x54a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step32736 : Forces 15 137 14 [1,3,13,10,9,0,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32737 : Forces 15 137 14 [1,3,0,10,9,13,0,8,6,0,12,11,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32738 : Forces 15 137 14 [1,3,0,10,9,0,13,8,6,0,12,11,5,2] [] Required := by
  refine priced 16 [(1,p 0xe98a48b520528e4c931439882c518828c2),(1,p 0x5cb524529044731431882c418820c2)] ?_
  decide +kernel

theorem step32739 : Forces 15 137 14 [1,3,0,10,9,0,0,8,6,13,12,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step24651 : Forces 15 137 13 [1,3,0,10,9,0,0,8,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step32735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32736⟩, True.intro⟩, True.intro⟩, step32737⟩, step32738⟩, True.intro⟩, True.intro⟩, step32739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13815 : Forces 15 137 12 [1,3,0,10,9,0,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24647⟩, True.intro⟩, True.intro⟩, step24648⟩, step24649⟩, True.intro⟩, True.intro⟩, step24650⟩, step24651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5980 : Forces 15 137 11 [1,3,0,10,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13810⟩, True.intro⟩, True.intro⟩, step13811⟩, step13812⟩, True.intro⟩, True.intro⟩, step13813⟩, step13814⟩, step13815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13816 : Forces 15 137 12 [1,3,0,0,9,10,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step13817 : Forces 15 137 12 [1,3,11,0,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13818 : Forces 15 137 12 [1,3,0,11,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13819 : Forces 15 137 12 [1,3,0,0,9,10,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step13820 : Forces 15 137 12 [1,3,0,0,9,10,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d4396918b41528e612729134618830c2),(172,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step24652 : Forces 15 137 13 [1,3,0,0,9,10,0,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32740 : Forces 15 137 14 [1,3,12,0,9,10,0,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32741 : Forces 15 137 14 [1,3,12,13,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32742 : Forces 15 137 14 [1,3,12,0,9,10,13,8,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xe9cc59b2d4916a40a51c68a41852082902),(526,p 0x1cc60a5282108)] ?_
  decide +kernel

theorem step32743 : Forces 15 137 14 [1,3,12,0,9,10,0,8,6,13,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32744 : Forces 15 137 14 [1,3,12,0,9,10,0,8,6,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step24653 : Forces 15 137 13 [1,3,12,0,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32741⟩, True.intro⟩, True.intro⟩, step32742⟩, True.intro⟩, True.intro⟩, step32743⟩, True.intro⟩, step32744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24654 : Forces 15 137 13 [1,3,0,12,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24655 : Forces 15 137 13 [1,3,0,0,9,10,12,8,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24656 : Forces 15 137 13 [1,3,0,0,9,10,0,8,6,12,11,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24657 : Forces 15 137 13 [1,3,0,0,9,10,0,8,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13821 : Forces 15 137 12 [1,3,0,0,9,10,0,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24653⟩, step24654⟩, True.intro⟩, True.intro⟩, step24655⟩, True.intro⟩, True.intro⟩, step24656⟩, True.intro⟩, step24657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24658 : Forces 15 137 13 [1,3,0,0,9,10,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24659 : Forces 15 137 13 [1,3,12,0,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24660 : Forces 15 137 13 [1,3,0,12,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step24661 : Forces 15 137 13 [1,3,0,0,9,10,12,8,6,0,0,11,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step24662 : Forces 15 137 13 [1,3,0,0,9,10,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step32745 : Forces 15 137 14 [1,3,0,0,9,10,0,8,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32746 : Forces 15 137 14 [1,3,13,0,9,10,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32747 : Forces 15 137 14 [1,3,0,13,9,10,0,8,6,0,12,11,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32748 : Forces 15 137 14 [1,3,0,0,9,10,13,8,6,0,12,11,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step32749 : Forces 15 137 14 [1,3,0,0,9,10,0,8,6,13,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step24663 : Forces 15 137 13 [1,3,0,0,9,10,0,8,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step32745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32746⟩, step32747⟩, True.intro⟩, True.intro⟩, step32748⟩, True.intro⟩, True.intro⟩, step32749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13822 : Forces 15 137 12 [1,3,0,0,9,10,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24659⟩, step24660⟩, True.intro⟩, True.intro⟩, step24661⟩, True.intro⟩, True.intro⟩, step24662⟩, step24663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5981 : Forces 15 137 11 [1,3,0,0,9,10,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13817⟩, step13818⟩, True.intro⟩, True.intro⟩, step13819⟩, True.intro⟩, True.intro⟩, step13820⟩, step13821⟩, step13822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5982 : Forces 15 137 11 [1,3,0,0,9,0,10,8,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d75d314916a40a51c992628f2c518828c2),(476,p 0x1d7592d4916a40a51c990628d2c518828c2),(477,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step5983 : Forces 15 137 11 [1,3,0,0,9,0,0,8,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(98,p 0x1d74e5a872d235682ea94629134618830c2),(294,p 0x1d74e5a872d231682ea92628f34618830c2),(98,p 0x1d74e5a862d22d682a990628d2c518828c2),(294,p 0x1d74c5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13823 : Forces 15 137 12 [1,3,0,0,9,0,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step13824 : Forces 15 137 12 [1,3,11,0,9,0,0,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13825 : Forces 15 137 12 [1,3,0,11,9,0,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24664 : Forces 15 137 13 [1,3,0,0,9,11,0,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32750 : Forces 15 137 14 [1,3,12,0,9,11,0,8,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32751 : Forces 15 137 14 [1,3,12,13,9,11,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32752 : Forces 15 137 14 [1,3,12,0,9,11,13,8,6,0,10,0,5,2] [] Required := by
  refine priced 10005 [(323,p 0x1d398b3a72922d4816a38a51878c41862083102),(645,p 0xe9cc5992d4916a40a51c68a41852082902),(1613,p 0x6318)] ?_
  decide +kernel

theorem step32753 : Forces 15 137 14 [1,3,12,0,9,11,0,8,6,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32754 : Forces 15 137 14 [1,3,12,0,9,11,0,8,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24665 : Forces 15 137 13 [1,3,12,0,9,11,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32751⟩, True.intro⟩, True.intro⟩, step32752⟩, True.intro⟩, True.intro⟩, step32753⟩, True.intro⟩, step32754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24666 : Forces 15 137 13 [1,3,0,12,9,11,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24667 : Forces 15 137 13 [1,3,0,0,9,11,12,8,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24668 : Forces 15 137 13 [1,3,0,0,9,11,0,8,6,12,10,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step32755 : Forces 15 137 14 [1,3,0,0,9,11,0,8,6,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32756 : Forces 15 137 14 [1,3,13,0,9,11,0,8,6,0,10,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32757 : Forces 15 137 14 [1,3,0,13,9,11,0,8,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step32758 : Forces 15 137 14 [1,3,0,0,9,11,13,8,6,0,10,12,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step32759 : Forces 15 137 14 [1,3,0,0,9,11,0,8,6,13,10,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step24669 : Forces 15 137 13 [1,3,0,0,9,11,0,8,6,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step32755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32756⟩, step32757⟩, True.intro⟩, True.intro⟩, step32758⟩, True.intro⟩, True.intro⟩, step32759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13826 : Forces 15 137 12 [1,3,0,0,9,11,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24665⟩, step24666⟩, True.intro⟩, True.intro⟩, step24667⟩, True.intro⟩, True.intro⟩, step24668⟩, True.intro⟩, step24669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13827 : Forces 15 137 12 [1,3,0,0,9,0,11,8,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0xe9cc59d314916a40a51c992628f2c518828c2),(223,p 0xe9cc5992d4916a40a51c990628d2c518828c2),(222,p 0x74e62cb96a48a52098e628d24418820c2),(444,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step13828 : Forces 15 137 12 [1,3,0,0,9,0,0,8,6,11,10,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step24670 : Forces 15 137 13 [1,3,0,0,9,0,0,8,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step24671 : Forces 15 137 13 [1,3,12,0,9,0,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24672 : Forces 15 137 13 [1,3,0,12,9,0,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step24673 : Forces 15 137 13 [1,3,0,0,9,12,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step24674 : Forces 15 137 13 [1,3,0,0,9,0,12,8,6,0,10,11,5,2] [] Required := by
  refine collision 6 9 10 13 26 ?_
  decide +kernel

theorem step24675 : Forces 15 137 13 [1,3,0,0,9,0,0,8,6,12,10,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step13829 : Forces 15 137 12 [1,3,0,0,9,0,0,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step24670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24671⟩, step24672⟩, True.intro⟩, step24673⟩, step24674⟩, True.intro⟩, True.intro⟩, step24675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5984 : Forces 15 137 11 [1,3,0,0,9,0,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13824⟩, step13825⟩, True.intro⟩, step13826⟩, step13827⟩, True.intro⟩, True.intro⟩, step13828⟩, True.intro⟩, step13829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13830 : Forces 15 137 12 [1,3,0,0,9,0,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step13831 : Forces 15 137 12 [1,3,11,0,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step24676 : Forces 15 137 13 [1,3,0,11,9,0,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step24677 : Forces 15 137 13 [1,3,12,11,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32760 : Forces 15 137 14 [1,3,0,11,9,12,0,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step32761 : Forces 15 137 14 [1,3,13,11,9,12,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32762 : Forces 15 137 14 [1,3,0,11,9,12,13,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32763 : Forces 15 137 14 [1,3,0,11,9,12,0,8,6,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32764 : Forces 15 137 14 [1,3,0,11,9,12,0,8,6,0,13,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24678 : Forces 15 137 13 [1,3,0,11,9,12,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32762⟩, True.intro⟩, True.intro⟩, step32763⟩, step32764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24679 : Forces 15 137 13 [1,3,0,11,9,0,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step24680 : Forces 15 137 13 [1,3,0,11,9,0,0,8,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(247,p 0x3a72d439691ab415549314418834618830c2),(494,p 0x3a72d4316916b4154c831439882c518828c2),(864,p 0xb5ac89a318a1c318818c2),(123,p 0x1e318c)] ?_
  decide +kernel

theorem step32765 : Forces 15 137 14 [1,3,0,11,9,0,0,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a4154c8314398834518828c2),(2,p 0x172d4914a413447314318824418820c2),(2,p 0x54a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step32766 : Forces 15 137 14 [1,3,13,11,9,0,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32767 : Forces 15 137 14 [1,3,0,11,9,13,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step32768 : Forces 15 137 14 [1,3,0,11,9,0,13,8,6,0,12,10,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step32769 : Forces 15 137 14 [1,3,0,11,9,0,0,8,6,13,12,10,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step24681 : Forces 15 137 13 [1,3,0,11,9,0,0,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step32765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32766⟩, True.intro⟩, True.intro⟩, step32767⟩, step32768⟩, True.intro⟩, True.intro⟩, step32769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13832 : Forces 15 137 12 [1,3,0,11,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24677⟩, True.intro⟩, True.intro⟩, step24678⟩, step24679⟩, True.intro⟩, True.intro⟩, step24680⟩, step24681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24682 : Forces 15 137 13 [1,3,0,0,9,11,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24683 : Forces 15 137 13 [1,3,12,0,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32770 : Forces 15 137 14 [1,3,0,12,9,11,0,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step32771 : Forces 15 137 14 [1,3,13,12,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32772 : Forces 15 137 14 [1,3,0,12,9,11,13,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32773 : Forces 15 137 14 [1,3,0,12,9,11,0,8,6,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32774 : Forces 15 137 14 [1,3,0,12,9,11,0,8,6,0,13,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24684 : Forces 15 137 13 [1,3,0,12,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32772⟩, True.intro⟩, True.intro⟩, step32773⟩, step32774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24685 : Forces 15 137 13 [1,3,0,0,9,11,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24686 : Forces 15 137 13 [1,3,0,0,9,11,0,8,6,12,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step32775 : Forces 15 137 14 [1,3,0,0,9,11,0,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32776 : Forces 15 137 14 [1,3,13,0,9,11,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32777 : Forces 15 137 14 [1,3,0,13,9,11,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step32778 : Forces 15 137 14 [1,3,0,0,9,11,13,8,6,0,12,10,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step32779 : Forces 15 137 14 [1,3,0,0,9,11,0,8,6,13,12,10,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step24687 : Forces 15 137 13 [1,3,0,0,9,11,0,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step32775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32776⟩, step32777⟩, True.intro⟩, True.intro⟩, step32778⟩, True.intro⟩, True.intro⟩, step32779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13833 : Forces 15 137 12 [1,3,0,0,9,11,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24683⟩, step24684⟩, True.intro⟩, True.intro⟩, step24685⟩, True.intro⟩, True.intro⟩, step24686⟩, step24687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13834 : Forces 15 137 12 [1,3,0,0,9,0,11,8,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c992628f2c518828c2),(1000,p 0x1954a52478c628b1c318818c2),(333,p 0x65529490c630b1c318818c2)] ?_
  decide +kernel

theorem step13835 : Forces 15 137 12 [1,3,0,0,9,0,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step24688 : Forces 15 137 13 [1,3,0,0,9,0,0,8,6,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step24689 : Forces 15 137 13 [1,3,12,0,9,0,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step24690 : Forces 15 137 13 [1,3,0,12,9,0,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step24691 : Forces 15 137 13 [1,3,0,0,9,12,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step24692 : Forces 15 137 13 [1,3,0,0,9,0,12,8,6,0,11,10,5,2] [] Required := by
  refine collision 6 9 10 13 26 ?_
  decide +kernel

theorem step24693 : Forces 15 137 13 [1,3,0,0,9,0,0,8,6,12,11,10,5,2] [] Required := by
  refine collision 7 10 10 13 26 ?_
  decide +kernel

theorem step13836 : Forces 15 137 12 [1,3,0,0,9,0,0,8,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step24688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24689⟩, step24690⟩, True.intro⟩, step24691⟩, step24692⟩, True.intro⟩, True.intro⟩, step24693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5985 : Forces 15 137 11 [1,3,0,0,9,0,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13831⟩, step13832⟩, True.intro⟩, step13833⟩, step13834⟩, True.intro⟩, True.intro⟩, step13835⟩, step13836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2538 : Forces 15 137 10 [1,3,0,0,9,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5979⟩, step5980⟩, True.intro⟩, step5981⟩, step5982⟩, True.intro⟩, True.intro⟩, step5983⟩, step5984⟩, step5985⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137

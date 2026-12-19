import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5986 : Forces 15 137 11 [1,3,0,0,0,9,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step5987 : Forces 15 137 11 [1,3,10,0,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step13837 : Forces 15 137 12 [1,3,0,10,0,9,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step13838 : Forces 15 137 12 [1,3,11,10,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13839 : Forces 15 137 12 [1,3,0,10,11,9,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13840 : Forces 15 137 12 [1,3,0,10,0,9,11,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13841 : Forces 15 137 12 [1,3,0,10,0,9,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(3,p 0xeba72d4396918b41528e626394834618830c2),(4,p 0x3ac96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step13842 : Forces 15 137 12 [1,3,0,10,0,9,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13843 : Forces 15 137 12 [1,3,0,10,0,9,0,8,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x75d394918a41528e626414834618830c2),(151,p 0x7572d4914a41324e61e314824418820c2),(303,p 0x757294914a41320e61a314824418820c2),(303,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step5988 : Forces 15 137 11 [1,3,0,10,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13838⟩, True.intro⟩, step13839⟩, True.intro⟩, step13840⟩, True.intro⟩, True.intro⟩, step13841⟩, step13842⟩, step13843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13844 : Forces 15 137 12 [1,3,0,0,10,9,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step13845 : Forces 15 137 12 [1,3,11,0,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13846 : Forces 15 137 12 [1,3,0,11,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13847 : Forces 15 137 12 [1,3,0,0,10,9,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step13848 : Forces 15 137 12 [1,3,0,0,10,9,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d4396918b41528e612729134618830c2),(172,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step24694 : Forces 15 137 13 [1,3,0,0,10,9,0,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32780 : Forces 15 137 14 [1,3,12,0,10,9,0,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32781 : Forces 15 137 14 [1,3,12,13,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32782 : Forces 15 137 14 [1,3,12,0,10,9,13,8,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step32783 : Forces 15 137 14 [1,3,12,0,10,9,0,8,6,13,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32784 : Forces 15 137 14 [1,3,12,0,10,9,0,8,6,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step24695 : Forces 15 137 13 [1,3,12,0,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32781⟩, True.intro⟩, True.intro⟩, step32782⟩, True.intro⟩, True.intro⟩, step32783⟩, True.intro⟩, step32784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24696 : Forces 15 137 13 [1,3,0,12,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24697 : Forces 15 137 13 [1,3,0,0,10,9,12,8,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24698 : Forces 15 137 13 [1,3,0,0,10,9,0,8,6,12,11,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24699 : Forces 15 137 13 [1,3,0,0,10,9,0,8,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13849 : Forces 15 137 12 [1,3,0,0,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24695⟩, step24696⟩, True.intro⟩, True.intro⟩, step24697⟩, True.intro⟩, True.intro⟩, step24698⟩, True.intro⟩, step24699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24700 : Forces 15 137 13 [1,3,0,0,10,9,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24701 : Forces 15 137 13 [1,3,12,0,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24702 : Forces 15 137 13 [1,3,0,12,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step24703 : Forces 15 137 13 [1,3,0,0,10,9,12,8,6,0,0,11,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step24704 : Forces 15 137 13 [1,3,0,0,10,9,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step32785 : Forces 15 137 14 [1,3,0,0,10,9,0,8,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32786 : Forces 15 137 14 [1,3,13,0,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32787 : Forces 15 137 14 [1,3,0,13,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step32788 : Forces 15 137 14 [1,3,0,0,10,9,13,8,6,0,12,11,5,2] [] Required := by
  refine collision 5 8 10 14 30 ?_
  decide +kernel

theorem step32789 : Forces 15 137 14 [1,3,0,0,10,9,0,8,6,13,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step24705 : Forces 15 137 13 [1,3,0,0,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step32785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32786⟩, step32787⟩, True.intro⟩, True.intro⟩, step32788⟩, True.intro⟩, True.intro⟩, step32789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13850 : Forces 15 137 12 [1,3,0,0,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24701⟩, step24702⟩, True.intro⟩, True.intro⟩, step24703⟩, True.intro⟩, True.intro⟩, step24704⟩, step24705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5989 : Forces 15 137 11 [1,3,0,0,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13845⟩, step13846⟩, True.intro⟩, True.intro⟩, step13847⟩, True.intro⟩, True.intro⟩, step13848⟩, step13849⟩, step13850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5990 : Forces 15 137 11 [1,3,0,0,0,9,10,8,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x1d75d394918a40b51c528c55334618830c2),(882,p 0x75d5cb52452903cd24418820c2),(295,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step5991 : Forces 15 137 11 [1,3,0,0,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(290,p 0x1d74e5a872d235682e51cc4d134618830c2),(290,p 0x1d74e5a872d22d682a51cc4cf34618830c2),(290,p 0xeb25ad42d692641cc34b24418820c2),(289,p 0x1d2d6b2239cc3491c318818c2),(145,p 0x74b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step13851 : Forces 15 137 12 [1,3,0,0,0,9,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step13852 : Forces 15 137 12 [1,3,11,0,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13853 : Forces 15 137 12 [1,3,0,11,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24706 : Forces 15 137 13 [1,3,0,0,11,9,0,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32790 : Forces 15 137 14 [1,3,12,0,11,9,0,8,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32791 : Forces 15 137 14 [1,3,12,13,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32792 : Forces 15 137 14 [1,3,12,0,11,9,13,8,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step32793 : Forces 15 137 14 [1,3,12,0,11,9,0,8,6,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32794 : Forces 15 137 14 [1,3,12,0,11,9,0,8,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24707 : Forces 15 137 13 [1,3,12,0,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32791⟩, True.intro⟩, True.intro⟩, step32792⟩, True.intro⟩, True.intro⟩, step32793⟩, True.intro⟩, step32794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24708 : Forces 15 137 13 [1,3,0,12,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24709 : Forces 15 137 13 [1,3,0,0,11,9,12,8,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24710 : Forces 15 137 13 [1,3,0,0,11,9,0,8,6,12,10,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step32795 : Forces 15 137 14 [1,3,0,0,11,9,0,8,6,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32796 : Forces 15 137 14 [1,3,13,0,11,9,0,8,6,0,10,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32797 : Forces 15 137 14 [1,3,0,13,11,9,0,8,6,0,10,12,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32798 : Forces 15 137 14 [1,3,0,0,11,9,13,8,6,0,10,12,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step32799 : Forces 15 137 14 [1,3,0,0,11,9,0,8,6,13,10,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step24711 : Forces 15 137 13 [1,3,0,0,11,9,0,8,6,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step32795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32796⟩, step32797⟩, True.intro⟩, True.intro⟩, step32798⟩, True.intro⟩, True.intro⟩, step32799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13854 : Forces 15 137 12 [1,3,0,0,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24707⟩, step24708⟩, True.intro⟩, True.intro⟩, step24709⟩, True.intro⟩, True.intro⟩, step24710⟩, True.intro⟩, step24711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13855 : Forces 15 137 12 [1,3,0,0,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13856 : Forces 15 137 12 [1,3,0,0,0,9,0,8,6,11,10,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step13857 : Forces 15 137 12 [1,3,0,0,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5992 : Forces 15 137 11 [1,3,0,0,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13852⟩, step13853⟩, step13854⟩, True.intro⟩, step13855⟩, True.intro⟩, True.intro⟩, step13856⟩, True.intro⟩, step13857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13858 : Forces 15 137 12 [1,3,0,0,0,9,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step13859 : Forces 15 137 12 [1,3,11,0,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step24712 : Forces 15 137 13 [1,3,0,11,0,9,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step24713 : Forces 15 137 13 [1,3,12,11,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32800 : Forces 15 137 14 [1,3,0,11,12,9,0,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step32801 : Forces 15 137 14 [1,3,13,11,12,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32802 : Forces 15 137 14 [1,3,0,11,12,9,13,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32803 : Forces 15 137 14 [1,3,0,11,12,9,0,8,6,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32804 : Forces 15 137 14 [1,3,0,11,12,9,0,8,6,0,13,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step24714 : Forces 15 137 13 [1,3,0,11,12,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32802⟩, True.intro⟩, True.intro⟩, step32803⟩, step32804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24715 : Forces 15 137 13 [1,3,0,11,0,9,12,8,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3ae9ca48c5205a8e294626494834618830c2),(185,p 0x1d5cb524529029471e314824418820c2),(679,p 0xeae5a9229481e314824418820c2),(185,p 0xbaa529229481a314824418820c2)] ?_
  decide +kernel

theorem step32805 : Forces 15 137 14 [1,3,0,11,0,9,0,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step32806 : Forces 15 137 14 [1,3,13,11,0,9,0,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32807 : Forces 15 137 14 [1,3,0,11,13,9,0,8,6,12,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32808 : Forces 15 137 14 [1,3,0,11,0,9,13,8,6,12,0,10,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0x2d6b1629481c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step32809 : Forces 15 137 14 [1,3,0,11,0,9,0,8,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step24716 : Forces 15 137 13 [1,3,0,11,0,9,0,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32806⟩, True.intro⟩, step32807⟩, True.intro⟩, step32808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24717 : Forces 15 137 13 [1,3,0,11,0,9,0,8,6,0,12,10,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13860 : Forces 15 137 12 [1,3,0,11,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24713⟩, True.intro⟩, step24714⟩, True.intro⟩, step24715⟩, True.intro⟩, True.intro⟩, step24716⟩, step24717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24718 : Forces 15 137 13 [1,3,0,0,11,9,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24719 : Forces 15 137 13 [1,3,12,0,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32810 : Forces 15 137 14 [1,3,0,12,11,9,0,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step32811 : Forces 15 137 14 [1,3,13,12,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32812 : Forces 15 137 14 [1,3,0,12,11,9,13,8,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a40a51c528c34618830c2),(833,p 0x1d5ca524529024418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step32813 : Forces 15 137 14 [1,3,0,12,11,9,0,8,6,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32814 : Forces 15 137 14 [1,3,0,12,11,9,0,8,6,0,13,10,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step24720 : Forces 15 137 13 [1,3,0,12,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32812⟩, True.intro⟩, True.intro⟩, step32813⟩, step32814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24721 : Forces 15 137 13 [1,3,0,0,11,9,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24722 : Forces 15 137 13 [1,3,0,0,11,9,0,8,6,12,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step32815 : Forces 15 137 14 [1,3,0,0,11,9,0,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32816 : Forces 15 137 14 [1,3,13,0,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32817 : Forces 15 137 14 [1,3,0,13,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32818 : Forces 15 137 14 [1,3,0,0,11,9,13,8,6,0,12,10,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step32819 : Forces 15 137 14 [1,3,0,0,11,9,0,8,6,13,12,10,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step24723 : Forces 15 137 13 [1,3,0,0,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step32815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32816⟩, step32817⟩, True.intro⟩, True.intro⟩, step32818⟩, True.intro⟩, True.intro⟩, step32819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13861 : Forces 15 137 12 [1,3,0,0,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24719⟩, step24720⟩, True.intro⟩, True.intro⟩, step24721⟩, True.intro⟩, True.intro⟩, step24722⟩, step24723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13862 : Forces 15 137 12 [1,3,0,0,0,9,11,8,6,0,0,10,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step13863 : Forces 15 137 12 [1,3,0,0,0,9,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13864 : Forces 15 137 12 [1,3,0,0,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5993 : Forces 15 137 11 [1,3,0,0,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13859⟩, step13860⟩, step13861⟩, True.intro⟩, step13862⟩, True.intro⟩, True.intro⟩, step13863⟩, step13864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2539 : Forces 15 137 10 [1,3,0,0,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5987⟩, step5988⟩, step5989⟩, True.intro⟩, step5990⟩, True.intro⟩, True.intro⟩, step5991⟩, step5992⟩, step5993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2540 : Forces 15 137 10 [1,3,0,0,0,0,9,8,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step2541 : Forces 15 137 10 [1,3,0,0,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step5994 : Forces 15 137 11 [1,3,0,0,0,0,0,8,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c5245a9055344f34518828c2),(2,p 0x3a73165cb52452904d13cd24418820c2),(2,p 0x398c2a529244f3491c318818c2)] ?_
  decide +kernel

theorem step5995 : Forces 15 137 11 [1,3,10,0,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step5996 : Forces 15 137 11 [1,3,0,10,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 9996 [(111,p 0x1d398b3a729239482eaa6414834618830c2),(111,p 0x1d398b3a729231482eaa6414834618830c2),(222,p 0x1d398b325a922d482a9a231482c518828c2),(445,p 0x1d398b2e5a9229482689e314824418820c2),(444,p 0x1d398b2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step13865 : Forces 15 137 12 [1,3,0,0,10,0,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step13866 : Forces 15 137 12 [1,3,11,0,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13867 : Forces 15 137 12 [1,3,0,11,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24724 : Forces 15 137 13 [1,3,0,0,10,11,0,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32820 : Forces 15 137 14 [1,3,12,0,10,11,0,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32821 : Forces 15 137 14 [1,3,12,13,10,11,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32822 : Forces 15 137 14 [1,3,12,0,10,11,13,8,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32823 : Forces 15 137 14 [1,3,12,0,10,11,0,8,6,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32824 : Forces 15 137 14 [1,3,12,0,10,11,0,8,6,0,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step24725 : Forces 15 137 13 [1,3,12,0,10,11,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32821⟩, True.intro⟩, True.intro⟩, step32822⟩, True.intro⟩, True.intro⟩, step32823⟩, True.intro⟩, step32824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24726 : Forces 15 137 13 [1,3,0,12,10,11,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24727 : Forces 15 137 13 [1,3,0,0,10,11,12,8,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24728 : Forces 15 137 13 [1,3,0,0,10,11,0,8,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step24729 : Forces 15 137 13 [1,3,0,0,10,11,0,8,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step13868 : Forces 15 137 12 [1,3,0,0,10,11,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24725⟩, step24726⟩, True.intro⟩, True.intro⟩, step24727⟩, True.intro⟩, True.intro⟩, step24728⟩, True.intro⟩, step24729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13869 : Forces 15 137 12 [1,3,0,0,10,0,11,8,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0xe9cc59d314916a40a51c992628f2c518828c2),(223,p 0xe9cc5992d4916a40a51c990628d2c518828c2),(222,p 0x74e62cb96a48a52098e628d24418820c2),(444,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step13870 : Forces 15 137 12 [1,3,0,0,10,0,0,8,6,11,9,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62c731439892ea92628f34618830c2),(91,p 0x74e62c731431892e992628f34618830c2),(91,p 0x74e62c731431892a990628f34518828c2),(363,p 0x3a7316398a26990628d2c518828c2),(91,p 0x1d398b2688e628d24418820c2),(273,p 0x1d398b2688e628b24418820c2),(91,p 0x1d398b2688e628b24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step13871 : Forces 15 137 12 [1,3,0,0,10,0,0,8,6,0,9,11,5,2] [] Required := by
  refine priced 10001 [(116,p 0x3a729239482ea92629134618830c2),(233,p 0x3a62922d4826990628d2c518828c2),(930,p 0x2e5a9229482688e628d24418820c2),(233,p 0x2e529229482678c628b24318818c2)] ?_
  decide +kernel

theorem step5997 : Forces 15 137 11 [1,3,0,0,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13866⟩, step13867⟩, True.intro⟩, step13868⟩, step13869⟩, True.intro⟩, True.intro⟩, step13870⟩, True.intro⟩, step13871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13872 : Forces 15 137 12 [1,3,0,0,0,10,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step13873 : Forces 15 137 12 [1,3,11,0,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13874 : Forces 15 137 12 [1,3,0,11,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24730 : Forces 15 137 13 [1,3,0,0,11,10,0,8,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32825 : Forces 15 137 14 [1,3,12,0,11,10,0,8,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32826 : Forces 15 137 14 [1,3,12,13,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32827 : Forces 15 137 14 [1,3,12,0,11,10,13,8,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32828 : Forces 15 137 14 [1,3,12,0,11,10,0,8,6,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32829 : Forces 15 137 14 [1,3,12,0,11,10,0,8,6,0,9,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step24731 : Forces 15 137 13 [1,3,12,0,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32826⟩, True.intro⟩, True.intro⟩, step32827⟩, True.intro⟩, True.intro⟩, step32828⟩, True.intro⟩, step32829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24732 : Forces 15 137 13 [1,3,0,12,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24733 : Forces 15 137 13 [1,3,0,0,11,10,12,8,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24734 : Forces 15 137 13 [1,3,0,0,11,10,0,8,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step24735 : Forces 15 137 13 [1,3,0,0,11,10,0,8,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step13875 : Forces 15 137 12 [1,3,0,0,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24731⟩, step24732⟩, True.intro⟩, True.intro⟩, step24733⟩, True.intro⟩, True.intro⟩, step24734⟩, True.intro⟩, step24735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13876 : Forces 15 137 12 [1,3,0,0,0,10,11,8,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13877 : Forces 15 137 12 [1,3,0,0,0,10,0,8,6,11,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step13878 : Forces 15 137 12 [1,3,0,0,0,10,0,8,6,0,9,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5998 : Forces 15 137 11 [1,3,0,0,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13873⟩, step13874⟩, step13875⟩, True.intro⟩, step13876⟩, True.intro⟩, True.intro⟩, step13877⟩, True.intro⟩, step13878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5999 : Forces 15 137 11 [1,3,0,0,0,0,10,8,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6000 : Forces 15 137 11 [1,3,0,0,0,0,0,8,6,10,9,0,5,2] [] Required := by
  refine priced 1000001 [(11905,p 0xe9cc58e62873125554cf34618830c2),(23809,p 0xe9cc58e62873125554cf34518828c2),(11905,p 0xe9cc58e62873125534cf34518828c2),(47619,p 0x3a73164d13cd2c418820c2),(11905,p 0x3a73164d13cb2c418820c2),(11905,p 0x73184cf34b24318818c2),(11904,p 0x731844f3491c318818c2)] ?_
  decide +kernel

theorem step6001 : Forces 15 137 11 [1,3,0,0,0,0,0,8,6,0,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x64b52452904d13cd24418820c2)] ?_
  decide +kernel

theorem step2542 : Forces 15 137 10 [1,3,0,0,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5995⟩, step5996⟩, step5997⟩, step5998⟩, step5999⟩, True.intro⟩, True.intro⟩, step6000⟩, True.intro⟩, step6001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2543 : Forces 15 137 10 [1,3,0,0,0,0,0,8,6,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 13 14 ?_
  decide +kernel

theorem step2544 : Forces 15 137 10 [1,3,0,0,0,0,0,0,6,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a18b49755344f34518828c2),(2,p 0x75d2d6a16b4954d13cd24418820c2),(2,p 0xe96b59344f3491c318818c2)] ?_
  decide +kernel

theorem step2545 : Forces 15 137 10 [1,3,9,0,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac89e6962108)] ?_
  decide +kernel

end Pure15L137

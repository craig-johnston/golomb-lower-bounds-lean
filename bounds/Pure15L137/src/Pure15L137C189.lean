import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5970 : Forces 15 137 11 [1,3,0,9,0,0,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a9a2394834518828c2),(2,p 0x3aeae5a9229482689e314824418820c2),(2,p 0x75754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step5971 : Forces 15 137 11 [1,3,10,9,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step13781 : Forces 15 137 12 [1,3,0,9,10,0,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step13782 : Forces 15 137 12 [1,3,11,9,10,0,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13783 : Forces 15 137 12 [1,3,0,9,10,11,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13784 : Forces 15 137 12 [1,3,0,9,10,0,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step13785 : Forces 15 137 12 [1,3,0,9,10,0,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0xeba72d4396918b417549314418834618830c2),(156,p 0xeba72d4316916b4154c8314398834518828c2),(312,p 0xeba72d42d6916b4154c831439882c518828c2),(469,p 0x74b5ac89a318a24318818c2)] ?_
  decide +kernel

theorem step13786 : Forces 15 137 12 [1,3,0,9,10,0,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step24622 : Forces 15 137 13 [1,3,0,9,10,0,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step24623 : Forces 15 137 13 [1,3,12,9,10,0,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24624 : Forces 15 137 13 [1,3,0,9,10,12,0,8,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step32705 : Forces 15 137 14 [1,3,0,9,10,0,12,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32706 : Forces 15 137 14 [1,3,13,9,10,0,12,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32707 : Forces 15 137 14 [1,3,0,9,10,13,12,8,6,0,0,11,5,2] [] Required := by
  refine priced 9999 [(333,p 0x75d394918a40b51c528c34618830c2),(667,p 0x3ac96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step32708 : Forces 15 137 14 [1,3,0,9,10,0,12,8,6,13,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step32709 : Forces 15 137 14 [1,3,0,9,10,0,12,8,6,0,13,11,5,2] [] Required := by
  refine priced 16 [(1,p 0xe98a48b520528e4c931439882c518828c2),(1,p 0x5cb524529044731431882c418820c2)] ?_
  decide +kernel

theorem step24625 : Forces 15 137 13 [1,3,0,9,10,0,12,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step32705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32706⟩, True.intro⟩, True.intro⟩, step32707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32708⟩, step32709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24626 : Forces 15 137 13 [1,3,0,9,10,0,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step24627 : Forces 15 137 13 [1,3,0,9,10,0,0,8,6,0,12,11,5,2] [] Required := by
  refine priced 49 [(1,p 0x1d39491ca417549314498834618830c2),(1,p 0x1d314916a4154c831439882c518828c2),(4,p 0x172d4914a41344731431882c418820c2)] ?_
  decide +kernel

theorem step13787 : Forces 15 137 12 [1,3,0,9,10,0,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24623⟩, True.intro⟩, True.intro⟩, step24624⟩, step24625⟩, True.intro⟩, True.intro⟩, step24626⟩, step24627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5972 : Forces 15 137 11 [1,3,0,9,10,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13782⟩, True.intro⟩, True.intro⟩, step13783⟩, step13784⟩, True.intro⟩, True.intro⟩, step13785⟩, step13786⟩, step13787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13788 : Forces 15 137 12 [1,3,0,9,0,10,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step13789 : Forces 15 137 12 [1,3,11,9,0,10,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13790 : Forces 15 137 12 [1,3,0,9,11,10,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13791 : Forces 15 137 12 [1,3,0,9,0,10,11,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13792 : Forces 15 137 12 [1,3,0,9,0,10,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(3,p 0xeba72d4396918b41528e626394834618830c2),(4,p 0x3ac96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step13793 : Forces 15 137 12 [1,3,0,9,0,10,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13794 : Forces 15 137 12 [1,3,0,9,0,10,0,8,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x75d394918a41528e626414834618830c2),(151,p 0x7572d4914a41324e61e314824418820c2),(303,p 0x757294914a41320e61a314824418820c2),(303,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step5973 : Forces 15 137 11 [1,3,0,9,0,10,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13789⟩, True.intro⟩, step13790⟩, True.intro⟩, step13791⟩, True.intro⟩, True.intro⟩, step13792⟩, step13793⟩, step13794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13795 : Forces 15 137 12 [1,3,0,9,0,0,10,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step13796 : Forces 15 137 12 [1,3,11,9,0,0,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step13797 : Forces 15 137 12 [1,3,0,9,11,0,10,8,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13798 : Forces 15 137 12 [1,3,0,9,0,11,10,8,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13799 : Forces 15 137 12 [1,3,0,9,0,0,10,8,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13800 : Forces 15 137 12 [1,3,0,9,0,0,10,8,6,0,11,0,5,2] [] Required := by
  refine priced 10005 [(17,p 0xe9cc59d394918a40b51c9a639482c518828c2),(445,p 0xe9cc59d314916a40a51c9a639482c518828c2),(17,p 0xe9cc59d314916a40a51c99e31482c518828c2),(16,p 0xe9cc5992d4916a40a51c99e31482c518828c2),(165,p 0xe9cc5972d4916a40a51c99e31482c518828c2),(660,p 0x74e62cb96a48a52089e314824418820c2),(17,p 0x74e62cb96a48a520796294824418820c2)] ?_
  decide +kernel

theorem step13801 : Forces 15 137 12 [1,3,0,9,0,0,10,8,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step5974 : Forces 15 137 11 [1,3,0,9,0,0,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13796⟩, True.intro⟩, step13797⟩, step13798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13799⟩, step13800⟩, step13801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5975 : Forces 15 137 11 [1,3,0,9,0,0,0,8,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(250,p 0x1d74e5a872d239682eaaa494834618830c2),(83,p 0x1d74e5a872d239682eaa6414834618830c2),(167,p 0x1d74e5a872d231682aaa6414834618830c2),(667,p 0x7592d6a2679a294824418820c2)] ?_
  decide +kernel

theorem step5976 : Forces 15 137 11 [1,3,0,9,0,0,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 9996 [(111,p 0x1d398b3a729239482eaa6414834618830c2),(111,p 0x1d398b3a729231482eaa6414834618830c2),(222,p 0x1d398b325a922d482a9a231482c518828c2),(445,p 0x1d398b2e5a9229482689e314824418820c2),(444,p 0x1d398b2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step13802 : Forces 15 137 12 [1,3,0,9,0,0,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step13803 : Forces 15 137 12 [1,3,11,9,0,0,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step24628 : Forces 15 137 13 [1,3,0,9,11,0,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step24629 : Forces 15 137 13 [1,3,12,9,11,0,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32710 : Forces 15 137 14 [1,3,0,9,11,12,0,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step32711 : Forces 15 137 14 [1,3,13,9,11,12,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32712 : Forces 15 137 14 [1,3,0,9,11,12,13,8,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a40a51c528c34618830c2),(833,p 0x1d5ca524529024418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step32713 : Forces 15 137 14 [1,3,0,9,11,12,0,8,6,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32714 : Forces 15 137 14 [1,3,0,9,11,12,0,8,6,0,13,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step24630 : Forces 15 137 13 [1,3,0,9,11,12,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32712⟩, True.intro⟩, True.intro⟩, step32713⟩, step32714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24631 : Forces 15 137 13 [1,3,0,9,11,0,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step24632 : Forces 15 137 13 [1,3,0,9,11,0,0,8,6,12,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d439691ab417549314418834618830c2),(1,p 0x3a72d4396918b415549314418834618830c2),(3,p 0x2d6b22318c1c318818c2)] ?_
  decide +kernel

theorem step24633 : Forces 15 137 13 [1,3,0,9,11,0,0,8,6,0,12,10,5,2] [] Required := by
  refine priced 49 [(1,p 0x1d39491ca417549314498834618830c2),(1,p 0x1d314916a4154c831439882c518828c2),(4,p 0x172d4914a41344731431882c418820c2)] ?_
  decide +kernel

theorem step13804 : Forces 15 137 12 [1,3,0,9,11,0,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24629⟩, True.intro⟩, True.intro⟩, step24630⟩, step24631⟩, True.intro⟩, True.intro⟩, step24632⟩, step24633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24634 : Forces 15 137 13 [1,3,0,9,0,11,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step24635 : Forces 15 137 13 [1,3,12,9,0,11,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32715 : Forces 15 137 14 [1,3,0,9,12,11,0,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step32716 : Forces 15 137 14 [1,3,13,9,12,11,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32717 : Forces 15 137 14 [1,3,0,9,12,11,13,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32718 : Forces 15 137 14 [1,3,0,9,12,11,0,8,6,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32719 : Forces 15 137 14 [1,3,0,9,12,11,0,8,6,0,13,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step24636 : Forces 15 137 13 [1,3,0,9,12,11,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32717⟩, True.intro⟩, True.intro⟩, step32718⟩, step32719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24637 : Forces 15 137 13 [1,3,0,9,0,11,12,8,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3ae9ca48c5205a8e294626494834618830c2),(185,p 0x1d5cb524529029471e314824418820c2),(679,p 0xeae5a9229481e314824418820c2),(185,p 0xbaa529229481a314824418820c2)] ?_
  decide +kernel

theorem step32720 : Forces 15 137 14 [1,3,0,9,0,11,0,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step32721 : Forces 15 137 14 [1,3,13,9,0,11,0,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32722 : Forces 15 137 14 [1,3,0,9,13,11,0,8,6,12,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step32723 : Forces 15 137 14 [1,3,0,9,0,11,13,8,6,12,0,10,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0x2d6b1629481c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step32724 : Forces 15 137 14 [1,3,0,9,0,11,0,8,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step24638 : Forces 15 137 13 [1,3,0,9,0,11,0,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32721⟩, True.intro⟩, step32722⟩, True.intro⟩, step32723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24639 : Forces 15 137 13 [1,3,0,9,0,11,0,8,6,0,12,10,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13805 : Forces 15 137 12 [1,3,0,9,0,11,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24635⟩, True.intro⟩, step24636⟩, True.intro⟩, step24637⟩, True.intro⟩, True.intro⟩, step24638⟩, step24639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24640 : Forces 15 137 13 [1,3,0,9,0,0,11,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step24641 : Forces 15 137 13 [1,3,12,9,0,0,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step32725 : Forces 15 137 14 [1,3,0,9,12,0,11,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32726 : Forces 15 137 14 [1,3,13,9,12,0,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32727 : Forces 15 137 14 [1,3,0,9,12,13,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step32728 : Forces 15 137 14 [1,3,0,9,12,0,11,8,6,13,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step32729 : Forces 15 137 14 [1,3,0,9,12,0,11,8,6,0,13,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step24642 : Forces 15 137 13 [1,3,0,9,12,0,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32726⟩, True.intro⟩, True.intro⟩, step32727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32728⟩, step32729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24643 : Forces 15 137 13 [1,3,0,9,0,12,11,8,6,0,0,10,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3ae9ca48c5205a8e294626494834618830c2),(185,p 0x1d5cb524529029471e314824418820c2),(679,p 0xeae5a9229481e314824418820c2),(185,p 0xbaa529229481a314824418820c2)] ?_
  decide +kernel

theorem step24644 : Forces 15 137 13 [1,3,0,9,0,0,11,8,6,12,0,10,5,2] [] Required := by
  refine priced 10004 [(460,p 0x1d396a1ab48b5a0aa639482c518828c2),(230,p 0x1d396a1ab48b5a09a239482c518828c2),(115,p 0xe96b50b5a499e314824418820c2),(1034,p 0xb5ac79629481c318818c2)] ?_
  decide +kernel

theorem step24645 : Forces 15 137 13 [1,3,0,9,0,0,11,8,6,0,12,10,5,2] [] Required := by
  refine priced 5001 [(111,p 0x1d394918a40b51c9a639482c518828c2),(611,p 0xb96a48a52089e314824418820c2),(56,p 0xb96a48a52089a294824418820c2)] ?_
  decide +kernel

theorem step13806 : Forces 15 137 12 [1,3,0,9,0,0,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24641⟩, True.intro⟩, step24642⟩, step24643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24644⟩, step24645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13807 : Forces 15 137 12 [1,3,0,9,0,0,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13808 : Forces 15 137 12 [1,3,0,9,0,0,0,8,6,0,11,10,5,2] [] Required := by
  refine priced 9996 [(123,p 0x3a729239482eaa6414834618830c2),(124,p 0x3a62922d482a9a231482c518828c2),(247,p 0x325a9229482689e314824418820c2),(741,p 0x2e5a9229482689e314824418820c2),(246,p 0x2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step5977 : Forces 15 137 11 [1,3,0,9,0,0,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13803⟩, True.intro⟩, step13804⟩, step13805⟩, step13806⟩, True.intro⟩, True.intro⟩, step13807⟩, step13808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2537 : Forces 15 137 10 [1,3,0,9,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5971⟩, True.intro⟩, step5972⟩, step5973⟩, step5974⟩, True.intro⟩, True.intro⟩, step5975⟩, step5976⟩, step5977⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6672 : Forces 14 118 9 [1,3,0,5,0,0,7,0,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c9a2394834518828c2),(2,p 0x366b166d554941c89e314824418820c2),(2,p 0xd9ac5954d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6673 : Forces 14 118 9 [1,3,8,5,0,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b36dae520e4d11ca40c51852882942),(2,p 0x366b166d554941c89e3148),(2,p 0xd9ac5954d321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6674 : Forces 14 118 9 [1,3,0,5,8,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 10001 [(112,p 0x1b358b36dae520e4c8314418834518828c2),(675,p 0x1b358b36dae520e4c8314398834518828c2),(112,p 0x1b358b36baa4a0e4c8314398834518828c2),(112,p 0x1b358b36aa64a0e44831439882c518828c2),(450,p 0xc6304210)] ?_
  decide +kernel

theorem step6675 : Forces 14 118 9 [1,3,0,5,0,8,7,0,0,0,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x1b358b36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step13993 : Forces 14 118 10 [1,3,0,5,0,0,7,8,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13994 : Forces 14 118 10 [1,3,9,5,0,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b6cb4a0524e4d11ca40c51852882942),(2,p 0x1b358b36a94940949c89e3148),(2,p 0x366b1655325281e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13995 : Forces 14 118 10 [1,3,0,5,9,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 10001 [(112,p 0xd9ac59b6cb4a0524e4c9314418834518828c2),(675,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(112,p 0xd9ac59b5ca4a04a4e4c8314398834518828c2),(112,p 0xd9ac59b5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step13996 : Forces 14 118 10 [1,3,0,5,0,9,7,8,0,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step13997 : Forces 14 118 10 [1,3,0,5,0,0,7,8,9,0,6,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step13998 : Forces 14 118 10 [1,3,0,5,0,0,7,8,0,9,6,0,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step13999 : Forces 14 118 10 [1,3,0,5,0,0,7,8,0,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step6676 : Forces 14 118 9 [1,3,0,5,0,0,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step13993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13994⟩, True.intro⟩, step13995⟩, step13996⟩, True.intro⟩, True.intro⟩, step13997⟩, step13998⟩, True.intro⟩, step13999⟩, True.intro⟩
  decide +kernel

theorem step14000 : Forces 14 118 10 [1,3,0,5,0,0,7,0,8,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14001 : Forces 14 118 10 [1,3,9,5,0,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4d11ca40c51852882942),(2,p 0x1b358b36529254941c89e3148),(2,p 0x1b358b14a51321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14002 : Forces 14 118 10 [1,3,0,5,9,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step14003 : Forces 14 118 10 [1,3,0,5,0,9,7,0,8,0,6,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14004 : Forces 14 118 10 [1,3,0,5,0,0,7,9,8,0,6,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step14005 : Forces 14 118 10 [1,3,0,5,0,0,7,0,8,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26894 : Forces 14 118 11 [1,3,0,5,0,0,7,0,8,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26895 : Forces 14 118 11 [1,3,10,5,0,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26896 : Forces 14 118 11 [1,3,0,5,10,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step26897 : Forces 14 118 11 [1,3,0,5,0,10,7,0,8,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step26898 : Forces 14 118 11 [1,3,0,5,0,0,7,10,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step26899 : Forces 14 118 11 [1,3,0,5,0,0,7,0,8,10,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14006 : Forces 14 118 10 [1,3,0,5,0,0,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step26894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26895⟩, True.intro⟩, step26896⟩, step26897⟩, True.intro⟩, step26898⟩, True.intro⟩, step26899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6677 : Forces 14 118 9 [1,3,0,5,0,0,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step14000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14001⟩, True.intro⟩, step14002⟩, step14003⟩, True.intro⟩, step14004⟩, True.intro⟩, step14005⟩, True.intro⟩, step14006⟩, True.intro⟩
  decide +kernel

theorem step6678 : Forces 14 118 9 [1,3,0,5,0,0,7,0,0,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b5ca41c9a2394834518828c2),(1,p 0x1b358b1ac51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step14007 : Forces 14 118 10 [1,3,0,5,0,0,7,0,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14008 : Forces 14 118 10 [1,3,9,5,0,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step14009 : Forces 14 118 10 [1,3,0,5,9,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step14010 : Forces 14 118 10 [1,3,0,5,0,9,7,0,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step14011 : Forces 14 118 10 [1,3,0,5,0,0,7,9,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step49604 : Forces 14 118 12 [1,3,0,5,0,0,7,0,9,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49605 : Forces 14 118 12 [1,3,11,5,0,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step49606 : Forces 14 118 12 [1,3,0,5,11,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step87660 : Forces 14 118 13 [1,3,0,5,0,11,7,0,9,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87661 : Forces 14 118 13 [1,3,12,5,0,11,7,0,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step87662 : Forces 14 118 13 [1,3,0,5,12,11,7,0,9,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step133267 : Forces 14 118 14 [1,3,0,5,0,11,7,12,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133268 : Forces 14 118 14 [1,3,13,5,0,11,7,12,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133269 : Forces 14 118 14 [1,3,0,5,13,11,7,12,9,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133270 : Forces 14 118 14 [1,3,0,5,0,11,7,12,9,13,6,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step87663 : Forces 14 118 13 [1,3,0,5,0,11,7,12,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step133267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133268⟩, True.intro⟩, step133269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87664 : Forces 14 118 13 [1,3,0,5,0,11,7,0,9,12,6,8,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step49607 : Forces 14 118 12 [1,3,0,5,0,11,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step87660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87661⟩, True.intro⟩, step87662⟩, True.intro⟩, True.intro⟩, step87663⟩, True.intro⟩, step87664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87665 : Forces 14 118 13 [1,3,0,5,0,0,7,11,9,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87666 : Forces 14 118 13 [1,3,12,5,0,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step133271 : Forces 14 118 14 [1,3,0,5,12,0,7,11,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133272 : Forces 14 118 14 [1,3,13,5,12,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133273 : Forces 14 118 14 [1,3,0,5,12,13,7,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step133274 : Forces 14 118 14 [1,3,0,5,12,0,7,11,9,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step87667 : Forces 14 118 13 [1,3,0,5,12,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step133271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133272⟩, True.intro⟩, True.intro⟩, step133273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133275 : Forces 14 118 14 [1,3,0,5,0,12,7,11,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133276 : Forces 14 118 14 [1,3,13,5,0,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133277 : Forces 14 118 14 [1,3,0,5,13,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133278 : Forces 14 118 14 [1,3,0,5,0,12,7,11,9,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step87668 : Forces 14 118 13 [1,3,0,5,0,12,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step133275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133276⟩, True.intro⟩, step133277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87669 : Forces 14 118 13 [1,3,0,5,0,0,7,11,9,12,6,8,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49608 : Forces 14 118 12 [1,3,0,5,0,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step87665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87666⟩, True.intro⟩, step87667⟩, step87668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49609 : Forces 14 118 12 [1,3,0,5,0,0,7,0,9,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26900 : Forces 14 118 11 [1,3,0,5,0,0,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step49604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49605⟩, True.intro⟩, step49606⟩, step49607⟩, True.intro⟩, step49608⟩, True.intro⟩, step49609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14012 : Forces 14 118 10 [1,3,0,5,0,0,7,0,9,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step26900
  decide +kernel

theorem step14013 : Forces 14 118 10 [1,3,0,5,0,0,7,0,0,9,6,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1b5ca41c8a239482c518828c2),(666,p 0x1554941c89e314824418820c2)] ?_
  decide +kernel

theorem step6679 : Forces 14 118 9 [1,3,0,5,0,0,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step14007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14008⟩, True.intro⟩, step14009⟩, step14010⟩, True.intro⟩, step14011⟩, step14012⟩, step14013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2998 : Forces 14 118 8 [1,3,0,5,0,0,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step6672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6673⟩, True.intro⟩, step6674⟩, step6675⟩, True.intro⟩, step6676⟩, step6677⟩, step6678⟩, True.intro⟩, step6679⟩, True.intro⟩
  decide +kernel

theorem step6680 : Forces 14 118 9 [1,3,0,5,0,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a9a2394834518828c2),(2,p 0x366b166d529282689e314824418820c2),(2,p 0xd9ac5954c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6681 : Forces 14 118 9 [1,3,8,5,0,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b36d9694154d11ca40c51852882942),(2,p 0x366b166d529282689e3148),(2,p 0xd9ac5954c94a089e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6682 : Forces 14 118 9 [1,3,0,5,8,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 9999 [(690,p 0x1b358b36d9694154c8314398834518828c2),(344,p 0x1b358b36b94941344831439882c518828c2),(345,p 0x6b1825291e318c)] ?_
  decide +kernel

theorem step14014 : Forces 14 118 10 [1,3,0,5,0,8,0,7,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14015 : Forces 14 118 10 [1,3,9,5,0,8,0,7,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(2,p 0x1b358b36a94941320e61e3148),(2,p 0x6cd62caa64a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14016 : Forces 14 118 10 [1,3,0,5,9,8,0,7,0,0,6,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step14017 : Forces 14 118 10 [1,3,0,5,0,8,9,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step14018 : Forces 14 118 10 [1,3,0,5,0,8,0,7,9,0,6,0,2] [] Required := by
  refine priced 102 [(4,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41524e622414834618830c2),(2,p 0xd9ac59b2d4914a41320e61a314824418820c2),(5,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14019 : Forces 14 118 10 [1,3,0,5,0,8,0,7,0,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step26901 : Forces 14 118 11 [1,3,0,5,0,8,0,7,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26902 : Forces 14 118 11 [1,3,10,5,0,8,0,7,0,0,6,9,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26903 : Forces 14 118 11 [1,3,0,5,10,8,0,7,0,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step26904 : Forces 14 118 11 [1,3,0,5,0,8,10,7,0,0,6,9,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step26905 : Forces 14 118 11 [1,3,0,5,0,8,0,7,10,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step26906 : Forces 14 118 11 [1,3,0,5,0,8,0,7,0,10,6,9,2] [] Required := by
  refine priced 9997 [(333,p 0xd98941524e62241482c518828c2),(1000,p 0xb94941320e61e31482c418820c2),(334,p 0x739c294a)] ?_
  decide +kernel

theorem step14020 : Forces 14 118 10 [1,3,0,5,0,8,0,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step26901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26902⟩, True.intro⟩, step26903⟩, True.intro⟩, step26904⟩, True.intro⟩, step26905⟩, step26906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6683 : Forces 14 118 9 [1,3,0,5,0,8,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14015⟩, True.intro⟩, step14016⟩, True.intro⟩, step14017⟩, True.intro⟩, step14018⟩, step14019⟩, True.intro⟩, step14020⟩, True.intro⟩
  decide +kernel

theorem step14021 : Forces 14 118 10 [1,3,0,5,0,0,8,7,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14022 : Forces 14 118 10 [1,3,9,5,0,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b6cb4a0524e4d11ca40c51852882942),(2,p 0x1b358b36a94940949c89e3148),(2,p 0x366b1655325281e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14023 : Forces 14 118 10 [1,3,0,5,9,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10001 [(112,p 0xd9ac59b6cb4a0524e4c9314418834518828c2),(675,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(112,p 0xd9ac59b5ca4a04a4e4c8314398834518828c2),(112,p 0xd9ac59b5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step14024 : Forces 14 118 10 [1,3,0,5,0,9,8,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step14025 : Forces 14 118 10 [1,3,0,5,0,0,8,7,9,0,6,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step14026 : Forces 14 118 10 [1,3,0,5,0,0,8,7,0,9,6,0,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step14027 : Forces 14 118 10 [1,3,0,5,0,0,8,7,0,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step6684 : Forces 14 118 9 [1,3,0,5,0,0,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14022⟩, True.intro⟩, step14023⟩, step14024⟩, True.intro⟩, True.intro⟩, step14025⟩, step14026⟩, True.intro⟩, step14027⟩, True.intro⟩
  decide +kernel

theorem step14028 : Forces 14 118 10 [1,3,0,5,0,0,0,7,8,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14029 : Forces 14 118 10 [1,3,9,5,0,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a4154d11ca40c51852882942),(2,p 0x1b358b36529229482689e3148),(2,p 0xd9ac58a52889e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14030 : Forces 14 118 10 [1,3,0,5,9,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b354916a4154c8314398834618830c2),(577,p 0xd9ac59b354916a4154c8314398834518828c2),(193,p 0xd9ac59b2d4916a4134c8314398834518828c2)] ?_
  decide +kernel

theorem step14031 : Forces 14 118 10 [1,3,0,5,0,9,0,7,8,0,6,0,2] [] Required := by
  refine priced 102 [(4,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41524e622414834618830c2),(2,p 0xd9ac59b2d4914a41320e61a314824418820c2),(5,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14032 : Forces 14 118 10 [1,3,0,5,0,0,9,7,8,0,6,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step14033 : Forces 14 118 10 [1,3,0,5,0,0,0,7,8,9,6,0,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step14034 : Forces 14 118 10 [1,3,0,5,0,0,0,7,8,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step6685 : Forces 14 118 9 [1,3,0,5,0,0,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step14028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14029⟩, True.intro⟩, step14030⟩, step14031⟩, step14032⟩, True.intro⟩, True.intro⟩, step14033⟩, True.intro⟩, step14034⟩, True.intro⟩
  decide +kernel

theorem step6686 : Forces 14 118 9 [1,3,0,5,0,0,0,7,0,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b2d282a9a2394834518828c2),(1,p 0x1b358b1ac51529282689e314824418820c2)] ?_
  decide +kernel

theorem step14035 : Forces 14 118 10 [1,3,0,5,0,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14036 : Forces 14 118 10 [1,3,9,5,0,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step14037 : Forces 14 118 10 [1,3,0,5,9,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step49610 : Forces 14 118 12 [1,3,0,5,0,9,0,7,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49611 : Forces 14 118 12 [1,3,11,5,0,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step49612 : Forces 14 118 12 [1,3,0,5,11,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step87670 : Forces 14 118 13 [1,3,0,5,0,9,11,7,0,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87671 : Forces 14 118 13 [1,3,12,5,0,9,11,7,0,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step133279 : Forces 14 118 14 [1,3,0,5,12,9,11,7,0,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step133280 : Forces 14 118 14 [1,3,13,5,12,9,11,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133281 : Forces 14 118 14 [1,3,0,5,12,9,11,7,13,0,6,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step133282 : Forces 14 118 14 [1,3,0,5,12,9,11,7,0,13,6,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step87672 : Forces 14 118 13 [1,3,0,5,12,9,11,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step133279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133281⟩, step133282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133283 : Forces 14 118 14 [1,3,0,5,0,9,11,7,12,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133284 : Forces 14 118 14 [1,3,13,5,0,9,11,7,12,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133285 : Forces 14 118 14 [1,3,0,5,13,9,11,7,12,0,6,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133286 : Forces 14 118 14 [1,3,0,5,0,9,11,7,12,13,6,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step87673 : Forces 14 118 13 [1,3,0,5,0,9,11,7,12,0,6,8,2] [] Required := by
  refine splitGap ?_ step133283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133284⟩, True.intro⟩, step133285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87674 : Forces 14 118 13 [1,3,0,5,0,9,11,7,0,12,6,8,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49613 : Forces 14 118 12 [1,3,0,5,0,9,11,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step87670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87671⟩, True.intro⟩, step87672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87673⟩, step87674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87675 : Forces 14 118 13 [1,3,0,5,0,9,0,7,11,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87676 : Forces 14 118 13 [1,3,12,5,0,9,0,7,11,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step87677 : Forces 14 118 13 [1,3,0,5,12,9,0,7,11,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133287 : Forces 14 118 14 [1,3,0,5,0,9,12,7,11,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133288 : Forces 14 118 14 [1,3,13,5,0,9,12,7,11,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133289 : Forces 14 118 14 [1,3,0,5,13,9,12,7,11,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133290 : Forces 14 118 14 [1,3,0,5,0,9,12,7,11,13,6,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step87678 : Forces 14 118 13 [1,3,0,5,0,9,12,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step133287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133288⟩, True.intro⟩, step133289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87679 : Forces 14 118 13 [1,3,0,5,0,9,0,7,11,12,6,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49614 : Forces 14 118 12 [1,3,0,5,0,9,0,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step87675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87676⟩, True.intro⟩, step87677⟩, True.intro⟩, step87678⟩, True.intro⟩, True.intro⟩, step87679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49615 : Forces 14 118 12 [1,3,0,5,0,9,0,7,0,11,6,8,2] [] Required := by
  refine priced 9997 [(256,p 0xd9a941524e622414834618830c2),(129,p 0xc94941320e61e394824418820c2),(512,p 0xb94941320e61e394824418820c2),(129,p 0xb94941320e61e314824418820c2),(384,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26907 : Forces 14 118 11 [1,3,0,5,0,9,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step49610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49611⟩, True.intro⟩, step49612⟩, True.intro⟩, step49613⟩, True.intro⟩, step49614⟩, step49615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14038 : Forces 14 118 10 [1,3,0,5,0,9,0,7,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step26907
  decide +kernel

theorem step14039 : Forces 14 118 10 [1,3,0,5,0,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step14040 : Forces 14 118 10 [1,3,0,5,0,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step14041 : Forces 14 118 10 [1,3,0,5,0,0,0,7,0,9,6,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1b2d282a8a239482c518828c2),(666,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step6687 : Forces 14 118 9 [1,3,0,5,0,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step14035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14036⟩, True.intro⟩, step14037⟩, step14038⟩, step14039⟩, True.intro⟩, step14040⟩, step14041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2999 : Forces 14 118 8 [1,3,0,5,0,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step6680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6681⟩, True.intro⟩, step6682⟩, step6683⟩, step6684⟩, True.intro⟩, step6685⟩, step6686⟩, True.intro⟩, step6687⟩, True.intro⟩
  decide +kernel

end Pure14L118

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6640 : Forces 14 118 9 [1,3,0,5,0,0,0,0,6,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa9a2394834518828c2),(2,p 0x366b166ca524aa689e314824418820c2),(2,p 0x366b16294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6641 : Forces 14 118 9 [1,3,8,5,0,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d54d11ca40c51852882942),(2,p 0x366b166ca524aa689e3148),(2,p 0x366b16294a2689e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6642 : Forces 14 118 9 [1,3,0,5,8,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 5001 [(435,p 0x1b358b366a925d54c8314398834518828c2),(72,p 0x1b358b2e52924d344731439882c518828c2),(145,p 0xd63099e318c)] ?_
  decide +kernel

theorem step13940 : Forces 14 118 10 [1,3,0,5,0,8,0,0,6,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13941 : Forces 14 118 10 [1,3,9,5,0,8,0,0,6,0,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492ea9273111ca40c51852882942),(2,p 0x1b358b36529255320e61e3148),(2,p 0x1b358b14a513447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13942 : Forces 14 118 10 [1,3,0,5,9,8,0,0,6,0,7,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492ea92730839439c834518828c2),(217,p 0xd9ac58a5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step13943 : Forces 14 118 10 [1,3,0,5,0,8,9,0,6,0,7,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step13944 : Forces 14 118 10 [1,3,0,5,0,8,0,9,6,0,7,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b354918a41524e622414834618830c2),(1,p 0xd9ac59b2d4914a41324e61e314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step13945 : Forces 14 118 10 [1,3,0,5,0,8,0,0,6,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26820 : Forces 14 118 11 [1,3,0,5,0,8,0,0,6,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26821 : Forces 14 118 11 [1,3,10,5,0,8,0,0,6,0,7,9,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step26822 : Forces 14 118 11 [1,3,0,5,10,8,0,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step26823 : Forces 14 118 11 [1,3,0,5,0,8,10,0,6,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step26824 : Forces 14 118 11 [1,3,0,5,0,8,0,10,6,0,7,9,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step26825 : Forces 14 118 11 [1,3,0,5,0,8,0,0,6,10,7,9,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step13946 : Forces 14 118 10 [1,3,0,5,0,8,0,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step26820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26821⟩, True.intro⟩, step26822⟩, True.intro⟩, step26823⟩, step26824⟩, True.intro⟩, step26825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6643 : Forces 14 118 9 [1,3,0,5,0,8,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step13940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13941⟩, True.intro⟩, step13942⟩, True.intro⟩, step13943⟩, step13944⟩, True.intro⟩, step13945⟩, True.intro⟩, step13946⟩, True.intro⟩
  decide +kernel

theorem step13947 : Forces 14 118 10 [1,3,0,5,0,0,8,0,6,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13948 : Forces 14 118 10 [1,3,9,5,0,0,8,0,6,0,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4d11ca40c51852882942),(2,p 0x1b358b36529254941c89e3148),(2,p 0x1b358b14a51321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13949 : Forces 14 118 10 [1,3,0,5,9,0,8,0,6,0,7,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step13950 : Forces 14 118 10 [1,3,0,5,0,9,8,0,6,0,7,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step13951 : Forces 14 118 10 [1,3,0,5,0,0,8,9,6,0,7,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step13952 : Forces 14 118 10 [1,3,0,5,0,0,8,0,6,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26826 : Forces 14 118 11 [1,3,0,5,0,0,8,0,6,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26827 : Forces 14 118 11 [1,3,10,5,0,0,8,0,6,0,7,9,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step26828 : Forces 14 118 11 [1,3,0,5,10,0,8,0,6,0,7,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b31492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step26829 : Forces 14 118 11 [1,3,0,5,0,10,8,0,6,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step26830 : Forces 14 118 11 [1,3,0,5,0,0,8,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step26831 : Forces 14 118 11 [1,3,0,5,0,0,8,0,6,10,7,9,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step13953 : Forces 14 118 10 [1,3,0,5,0,0,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step26826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26827⟩, True.intro⟩, step26828⟩, step26829⟩, True.intro⟩, step26830⟩, True.intro⟩, step26831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6644 : Forces 14 118 9 [1,3,0,5,0,0,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step13947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13948⟩, True.intro⟩, step13949⟩, step13950⟩, True.intro⟩, step13951⟩, True.intro⟩, step13952⟩, True.intro⟩, step13953⟩, True.intro⟩
  decide +kernel

theorem step13954 : Forces 14 118 10 [1,3,0,5,0,0,0,8,6,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13955 : Forces 14 118 10 [1,3,9,5,0,0,0,8,6,0,7,0,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step13956 : Forces 14 118 10 [1,3,0,5,9,0,0,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step13957 : Forces 14 118 10 [1,3,0,5,0,9,0,8,6,0,7,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b354918a41524e622414834618830c2),(1,p 0xd9ac59b2d4914a41324e61e314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step13958 : Forces 14 118 10 [1,3,0,5,0,0,9,8,6,0,7,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step13959 : Forces 14 118 10 [1,3,0,5,0,0,0,8,6,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a9a2394834518828c2),(2,p 0x366b16358a2689e314824418820c2),(2,p 0x6cd62c89e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26832 : Forces 14 118 11 [1,3,0,5,0,0,0,8,6,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26833 : Forces 14 118 11 [1,3,10,5,0,0,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 4 10 13 18 ?_
  decide +kernel

theorem step26834 : Forces 14 118 11 [1,3,0,5,10,0,0,8,6,0,7,9,2] [] Required := by
  refine priced 4999 [(345,p 0x1b354916a4154c8314398834518828c2),(172,p 0x1b2d4914a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step87535 : Forces 14 118 13 [1,3,0,5,0,10,0,8,6,0,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87536 : Forces 14 118 13 [1,3,12,5,0,10,0,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step87537 : Forces 14 118 13 [1,3,0,5,12,10,0,8,6,0,7,9,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133199 : Forces 14 118 14 [1,3,0,5,0,10,12,8,6,0,7,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133200 : Forces 14 118 14 [1,3,13,5,0,10,12,8,6,0,7,9,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step133201 : Forces 14 118 14 [1,3,0,5,13,10,12,8,6,0,7,9,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step133202 : Forces 14 118 14 [1,3,0,5,0,10,12,8,6,13,7,9,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step87538 : Forces 14 118 13 [1,3,0,5,0,10,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step133199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133200⟩, True.intro⟩, step133201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87539 : Forces 14 118 13 [1,3,0,5,0,10,0,8,6,12,7,9,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step49495 : Forces 14 118 12 [1,3,0,5,0,10,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step87535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87536⟩, True.intro⟩, step87537⟩, True.intro⟩, step87538⟩, True.intro⟩, True.intro⟩, step87539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26835 : Forces 14 118 11 [1,3,0,5,0,10,0,8,6,0,7,9,2] [] Required := by
  refine advance 11 13 ?_ step49495
  decide +kernel

theorem step26836 : Forces 14 118 11 [1,3,0,5,0,0,10,8,6,0,7,9,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step26837 : Forces 14 118 11 [1,3,0,5,0,0,0,8,6,10,7,9,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step13960 : Forces 14 118 10 [1,3,0,5,0,0,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step26832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26833⟩, True.intro⟩, step26834⟩, step26835⟩, step26836⟩, True.intro⟩, True.intro⟩, step26837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6645 : Forces 14 118 9 [1,3,0,5,0,0,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step13954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13955⟩, True.intro⟩, step13956⟩, step13957⟩, step13958⟩, True.intro⟩, True.intro⟩, step13959⟩, True.intro⟩, step13960⟩, True.intro⟩
  decide +kernel

theorem step6646 : Forces 14 118 9 [1,3,0,5,0,0,0,0,6,8,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa9a2394834518828c2),(2,p 0xd9ac58d628aa689e314824418820c2),(2,p 0x1b358b2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13961 : Forces 14 118 10 [1,3,0,5,0,0,0,0,6,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step13962 : Forces 14 118 10 [1,3,9,5,0,0,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 4 10 13 17 ?_
  decide +kernel

theorem step13963 : Forces 14 118 10 [1,3,0,5,9,0,0,0,6,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x366a925534c731439882c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step49496 : Forces 14 118 12 [1,3,0,5,0,9,0,0,6,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49497 : Forces 14 118 12 [1,3,11,5,0,9,0,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49498 : Forces 14 118 12 [1,3,0,5,11,9,0,0,6,0,7,8,2] [] Required := by
  refine priced 10002 [(455,p 0x1b354936a92730939439c834618830c2),(454,p 0x1b35492a992730839439c834518828c2),(455,p 0x2239ce),(454,p 0x39ce)] ?_
  decide +kernel

theorem step87540 : Forces 14 118 13 [1,3,0,5,0,9,11,0,6,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87541 : Forces 14 118 13 [1,3,12,5,0,9,11,0,6,0,7,8,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87542 : Forces 14 118 13 [1,3,0,5,12,9,11,0,6,0,7,8,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133203 : Forces 14 118 14 [1,3,0,5,0,9,11,12,6,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133204 : Forces 14 118 14 [1,3,13,5,0,9,11,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133205 : Forces 14 118 14 [1,3,0,5,13,9,11,12,6,0,7,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133206 : Forces 14 118 14 [1,3,0,5,0,9,11,12,6,13,7,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step87543 : Forces 14 118 13 [1,3,0,5,0,9,11,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step133203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133204⟩, True.intro⟩, step133205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87544 : Forces 14 118 13 [1,3,0,5,0,9,11,0,6,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49499 : Forces 14 118 12 [1,3,0,5,0,9,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step87540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87541⟩, True.intro⟩, step87542⟩, True.intro⟩, True.intro⟩, step87543⟩, True.intro⟩, step87544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49500 : Forces 14 118 12 [1,3,0,5,0,9,0,11,6,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step49501 : Forces 14 118 12 [1,3,0,5,0,9,0,0,6,11,7,8,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step26838 : Forces 14 118 11 [1,3,0,5,0,9,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step49496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49497⟩, True.intro⟩, step49498⟩, True.intro⟩, step49499⟩, step49500⟩, True.intro⟩, step49501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13964 : Forces 14 118 10 [1,3,0,5,0,9,0,0,6,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step26838
  decide +kernel

theorem step49502 : Forces 14 118 12 [1,3,0,5,0,0,9,0,6,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49503 : Forces 14 118 12 [1,3,11,5,0,0,9,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49504 : Forces 14 118 12 [1,3,0,5,11,0,9,0,6,0,7,8,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492e4a0e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c731439882c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step87545 : Forces 14 118 13 [1,3,0,5,0,11,9,0,6,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87546 : Forces 14 118 13 [1,3,12,5,0,11,9,0,6,0,7,8,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87547 : Forces 14 118 13 [1,3,0,5,12,11,9,0,6,0,7,8,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133207 : Forces 14 118 14 [1,3,0,5,0,11,9,12,6,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133208 : Forces 14 118 14 [1,3,13,5,0,11,9,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133209 : Forces 14 118 14 [1,3,0,5,13,11,9,12,6,0,7,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133210 : Forces 14 118 14 [1,3,0,5,0,11,9,12,6,13,7,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step87548 : Forces 14 118 13 [1,3,0,5,0,11,9,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step133207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133208⟩, True.intro⟩, step133209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87549 : Forces 14 118 13 [1,3,0,5,0,11,9,0,6,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49505 : Forces 14 118 12 [1,3,0,5,0,11,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step87545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87546⟩, True.intro⟩, step87547⟩, True.intro⟩, True.intro⟩, step87548⟩, True.intro⟩, step87549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49506 : Forces 14 118 12 [1,3,0,5,0,0,9,11,6,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step49507 : Forces 14 118 12 [1,3,0,5,0,0,9,0,6,11,7,8,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step26839 : Forces 14 118 11 [1,3,0,5,0,0,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step49502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49503⟩, True.intro⟩, step49504⟩, step49505⟩, True.intro⟩, step49506⟩, True.intro⟩, step49507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13965 : Forces 14 118 10 [1,3,0,5,0,0,9,0,6,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step26839
  decide +kernel

theorem step13966 : Forces 14 118 10 [1,3,0,5,0,0,0,9,6,0,7,8,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step13967 : Forces 14 118 10 [1,3,0,5,0,0,0,0,6,9,7,8,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step6647 : Forces 14 118 9 [1,3,0,5,0,0,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step13961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13962⟩, True.intro⟩, step13963⟩, step13964⟩, step13965⟩, step13966⟩, True.intro⟩, step13967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2983 : Forces 14 118 8 [1,3,0,5,0,0,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step6640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6641⟩, True.intro⟩, step6642⟩, step6643⟩, step6644⟩, step6645⟩, True.intro⟩, step6646⟩, True.intro⟩, step6647⟩, True.intro⟩
  decide +kernel

end Pure14L118

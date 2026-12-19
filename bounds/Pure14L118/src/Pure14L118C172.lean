import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6688 : Forces 14 118 9 [1,3,0,5,0,0,0,0,7,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa9a2394834518828c2),(2,p 0x366b166ca524aa689e314824418820c2),(2,p 0x366b16294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6689 : Forces 14 118 9 [1,3,8,5,0,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d54d11ca40c51852882942),(2,p 0x366b166ca524aa689e3148),(2,p 0x366b16294a2689e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6690 : Forces 14 118 9 [1,3,0,5,8,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 5001 [(435,p 0x1b358b366a925d54c8314398834518828c2),(72,p 0x1b358b2e52924d344731439882c518828c2),(145,p 0xd63099e318c)] ?_
  decide +kernel

theorem step14042 : Forces 14 118 10 [1,3,0,5,0,8,0,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14043 : Forces 14 118 10 [1,3,9,5,0,8,0,0,7,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492ea9273111ca40c51852882942),(2,p 0x1b358b36529255320e61e3148),(2,p 0x1b358b14a513447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14044 : Forces 14 118 10 [1,3,0,5,9,8,0,0,7,0,6,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492ea92730839439c834518828c2),(217,p 0xd9ac58a5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step14045 : Forces 14 118 10 [1,3,0,5,0,8,9,0,7,0,6,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14046 : Forces 14 118 10 [1,3,0,5,0,8,0,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(394,p 0xd9ac59b35491aa41728e626414834618830c2),(78,p 0xd9ac59b354916a41324e622394834518828c2),(79,p 0xd9ac59b354916a41324e61e39482c518828c2),(630,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14047 : Forces 14 118 10 [1,3,0,5,0,8,0,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26908 : Forces 14 118 11 [1,3,0,5,0,8,0,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26909 : Forces 14 118 11 [1,3,10,5,0,8,0,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26910 : Forces 14 118 11 [1,3,0,5,10,8,0,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step87680 : Forces 14 118 13 [1,3,0,5,0,8,10,0,7,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87681 : Forces 14 118 13 [1,3,12,5,0,8,10,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87682 : Forces 14 118 13 [1,3,0,5,12,8,10,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133291 : Forces 14 118 14 [1,3,0,5,0,8,10,12,7,0,6,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133292 : Forces 14 118 14 [1,3,13,5,0,8,10,12,7,0,6,9,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133293 : Forces 14 118 14 [1,3,0,5,13,8,10,12,7,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133294 : Forces 14 118 14 [1,3,0,5,0,8,10,12,7,13,6,9,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step87683 : Forces 14 118 13 [1,3,0,5,0,8,10,12,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step133291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133292⟩, True.intro⟩, step133293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87684 : Forces 14 118 13 [1,3,0,5,0,8,10,0,7,12,6,9,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step49616 : Forces 14 118 12 [1,3,0,5,0,8,10,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step87680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87681⟩, True.intro⟩, step87682⟩, True.intro⟩, True.intro⟩, step87683⟩, True.intro⟩, step87684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26911 : Forces 14 118 11 [1,3,0,5,0,8,10,0,7,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step49616
  decide +kernel

theorem step26912 : Forces 14 118 11 [1,3,0,5,0,8,0,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step26913 : Forces 14 118 11 [1,3,0,5,0,8,0,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14048 : Forces 14 118 10 [1,3,0,5,0,8,0,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step26908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26909⟩, True.intro⟩, step26910⟩, True.intro⟩, step26911⟩, step26912⟩, True.intro⟩, step26913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6691 : Forces 14 118 9 [1,3,0,5,0,8,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14043⟩, True.intro⟩, step14044⟩, True.intro⟩, step14045⟩, step14046⟩, True.intro⟩, step14047⟩, True.intro⟩, step14048⟩, True.intro⟩
  decide +kernel

theorem step14049 : Forces 14 118 10 [1,3,0,5,0,0,8,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14050 : Forces 14 118 10 [1,3,9,5,0,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4d11ca40c51852882942),(2,p 0x1b358b36529254941c89e3148),(2,p 0x1b358b14a51321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14051 : Forces 14 118 10 [1,3,0,5,9,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step14052 : Forces 14 118 10 [1,3,0,5,0,9,8,0,7,0,6,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step14053 : Forces 14 118 10 [1,3,0,5,0,0,8,9,7,0,6,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step14054 : Forces 14 118 10 [1,3,0,5,0,0,8,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26914 : Forces 14 118 11 [1,3,0,5,0,0,8,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26915 : Forces 14 118 11 [1,3,10,5,0,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26916 : Forces 14 118 11 [1,3,0,5,10,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step87685 : Forces 14 118 13 [1,3,0,5,0,10,8,0,7,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87686 : Forces 14 118 13 [1,3,12,5,0,10,8,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87687 : Forces 14 118 13 [1,3,0,5,12,10,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133295 : Forces 14 118 14 [1,3,0,5,0,10,8,12,7,0,6,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133296 : Forces 14 118 14 [1,3,13,5,0,10,8,12,7,0,6,9,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133297 : Forces 14 118 14 [1,3,0,5,13,10,8,12,7,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step133298 : Forces 14 118 14 [1,3,0,5,0,10,8,12,7,13,6,9,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step87688 : Forces 14 118 13 [1,3,0,5,0,10,8,12,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step133295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133296⟩, True.intro⟩, step133297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87689 : Forces 14 118 13 [1,3,0,5,0,10,8,0,7,12,6,9,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step49617 : Forces 14 118 12 [1,3,0,5,0,10,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step87685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87686⟩, True.intro⟩, step87687⟩, True.intro⟩, True.intro⟩, step87688⟩, True.intro⟩, step87689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26917 : Forces 14 118 11 [1,3,0,5,0,10,8,0,7,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step49617
  decide +kernel

theorem step26918 : Forces 14 118 11 [1,3,0,5,0,0,8,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step26919 : Forces 14 118 11 [1,3,0,5,0,0,8,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14055 : Forces 14 118 10 [1,3,0,5,0,0,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step26914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26915⟩, True.intro⟩, step26916⟩, step26917⟩, True.intro⟩, step26918⟩, True.intro⟩, step26919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6692 : Forces 14 118 9 [1,3,0,5,0,0,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14050⟩, True.intro⟩, step14051⟩, step14052⟩, True.intro⟩, step14053⟩, True.intro⟩, step14054⟩, True.intro⟩, step14055⟩, True.intro⟩
  decide +kernel

theorem step14056 : Forces 14 118 10 [1,3,0,5,0,0,0,8,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14057 : Forces 14 118 10 [1,3,9,5,0,0,0,8,7,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a4154d11ca40c51852882942),(2,p 0x1b358b36529229482689e3148),(2,p 0xd9ac58a52889e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14058 : Forces 14 118 10 [1,3,0,5,9,0,0,8,7,0,6,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b354916a4154c8314398834618830c2),(577,p 0xd9ac59b354916a4154c8314398834518828c2),(193,p 0xd9ac59b2d4916a4134c8314398834518828c2)] ?_
  decide +kernel

theorem step14059 : Forces 14 118 10 [1,3,0,5,0,9,0,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(394,p 0xd9ac59b35491aa41728e626414834618830c2),(78,p 0xd9ac59b354916a41324e622394834518828c2),(79,p 0xd9ac59b354916a41324e61e39482c518828c2),(630,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14060 : Forces 14 118 10 [1,3,0,5,0,0,9,8,7,0,6,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step14061 : Forces 14 118 10 [1,3,0,5,0,0,0,8,7,9,6,0,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step14062 : Forces 14 118 10 [1,3,0,5,0,0,0,8,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step6693 : Forces 14 118 9 [1,3,0,5,0,0,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14057⟩, True.intro⟩, step14058⟩, step14059⟩, step14060⟩, True.intro⟩, True.intro⟩, step14061⟩, True.intro⟩, step14062⟩, True.intro⟩
  decide +kernel

theorem step6694 : Forces 14 118 9 [1,3,0,5,0,0,0,0,7,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa9a2394834518828c2),(2,p 0xd9ac58d628aa689e314824418820c2),(2,p 0x1b358b2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14063 : Forces 14 118 10 [1,3,0,5,0,0,0,0,7,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step14064 : Forces 14 118 10 [1,3,9,5,0,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step14065 : Forces 14 118 10 [1,3,0,5,9,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step49618 : Forces 14 118 12 [1,3,0,5,0,9,0,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49619 : Forces 14 118 12 [1,3,11,5,0,9,0,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step49620 : Forces 14 118 12 [1,3,0,5,11,9,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step87690 : Forces 14 118 13 [1,3,0,5,0,9,11,0,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87691 : Forces 14 118 13 [1,3,12,5,0,9,11,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step87692 : Forces 14 118 13 [1,3,0,5,12,9,11,0,7,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step133299 : Forces 14 118 14 [1,3,0,5,0,9,11,12,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133300 : Forces 14 118 14 [1,3,13,5,0,9,11,12,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173739 : Forces 14 118 16 [1,3,0,5,13,9,11,12,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173740 : Forces 14 118 16 [1,3,15,5,13,9,11,12,7,0,6,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step173741 : Forces 14 118 16 [1,3,0,5,13,9,11,12,7,15,6,8,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step160703 : Forces 14 118 15 [1,3,0,5,13,9,11,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step173739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133301 : Forces 14 118 14 [1,3,0,5,13,9,11,12,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160703
  decide +kernel

theorem step133302 : Forces 14 118 14 [1,3,0,5,0,9,11,12,7,13,6,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step87693 : Forces 14 118 13 [1,3,0,5,0,9,11,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step133299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133300⟩, True.intro⟩, step133301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87694 : Forces 14 118 13 [1,3,0,5,0,9,11,0,7,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49621 : Forces 14 118 12 [1,3,0,5,0,9,11,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step87690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87691⟩, True.intro⟩, step87692⟩, True.intro⟩, True.intro⟩, step87693⟩, True.intro⟩, step87694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87695 : Forces 14 118 13 [1,3,0,5,0,9,0,11,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87696 : Forces 14 118 13 [1,3,12,5,0,9,0,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step87697 : Forces 14 118 13 [1,3,0,5,12,9,0,11,7,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133303 : Forces 14 118 14 [1,3,0,5,0,9,12,11,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133304 : Forces 14 118 14 [1,3,13,5,0,9,12,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133305 : Forces 14 118 14 [1,3,0,5,13,9,12,11,7,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133306 : Forces 14 118 14 [1,3,0,5,0,9,12,11,7,13,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step87698 : Forces 14 118 13 [1,3,0,5,0,9,12,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step133303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133304⟩, True.intro⟩, step133305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87699 : Forces 14 118 13 [1,3,0,5,0,9,0,11,7,12,6,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49622 : Forces 14 118 12 [1,3,0,5,0,9,0,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step87695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87696⟩, True.intro⟩, step87697⟩, True.intro⟩, step87698⟩, True.intro⟩, True.intro⟩, step87699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49623 : Forces 14 118 12 [1,3,0,5,0,9,0,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step26920 : Forces 14 118 11 [1,3,0,5,0,9,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step49618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49619⟩, True.intro⟩, step49620⟩, True.intro⟩, step49621⟩, step49622⟩, True.intro⟩, step49623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14066 : Forces 14 118 10 [1,3,0,5,0,9,0,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step26920
  decide +kernel

theorem step49624 : Forces 14 118 12 [1,3,0,5,0,0,9,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49625 : Forces 14 118 12 [1,3,11,5,0,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step49626 : Forces 14 118 12 [1,3,0,5,11,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step87700 : Forces 14 118 13 [1,3,0,5,0,11,9,0,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87701 : Forces 14 118 13 [1,3,12,5,0,11,9,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step87702 : Forces 14 118 13 [1,3,0,5,12,11,9,0,7,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step133307 : Forces 14 118 14 [1,3,0,5,0,11,9,12,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133308 : Forces 14 118 14 [1,3,13,5,0,11,9,12,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173742 : Forces 14 118 16 [1,3,0,5,13,11,9,12,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173743 : Forces 14 118 16 [1,3,15,5,13,11,9,12,7,0,6,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step173744 : Forces 14 118 16 [1,3,0,5,13,11,9,12,7,15,6,8,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step160704 : Forces 14 118 15 [1,3,0,5,13,11,9,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step173742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133309 : Forces 14 118 14 [1,3,0,5,13,11,9,12,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160704
  decide +kernel

theorem step133310 : Forces 14 118 14 [1,3,0,5,0,11,9,12,7,13,6,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step87703 : Forces 14 118 13 [1,3,0,5,0,11,9,12,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step133307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133308⟩, True.intro⟩, step133309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87704 : Forces 14 118 13 [1,3,0,5,0,11,9,0,7,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49627 : Forces 14 118 12 [1,3,0,5,0,11,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step87700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87701⟩, True.intro⟩, step87702⟩, True.intro⟩, True.intro⟩, step87703⟩, True.intro⟩, step87704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87705 : Forces 14 118 13 [1,3,0,5,0,0,9,11,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87706 : Forces 14 118 13 [1,3,12,5,0,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step133311 : Forces 14 118 14 [1,3,0,5,12,0,9,11,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133312 : Forces 14 118 14 [1,3,13,5,12,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173745 : Forces 14 118 16 [1,3,0,5,12,13,9,11,7,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173746 : Forces 14 118 16 [1,3,15,5,12,13,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step173747 : Forces 14 118 16 [1,3,0,5,12,13,9,11,7,15,6,8,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step160705 : Forces 14 118 15 [1,3,0,5,12,13,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step173745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133313 : Forces 14 118 14 [1,3,0,5,12,13,9,11,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160705
  decide +kernel

theorem step133314 : Forces 14 118 14 [1,3,0,5,12,0,9,11,7,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step87707 : Forces 14 118 13 [1,3,0,5,12,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step133311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133312⟩, True.intro⟩, True.intro⟩, step133313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133315 : Forces 14 118 14 [1,3,0,5,0,12,9,11,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133316 : Forces 14 118 14 [1,3,13,5,0,12,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step133317 : Forces 14 118 14 [1,3,0,5,13,12,9,11,7,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133318 : Forces 14 118 14 [1,3,0,5,0,12,9,11,7,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step87708 : Forces 14 118 13 [1,3,0,5,0,12,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step133315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133316⟩, True.intro⟩, step133317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87709 : Forces 14 118 13 [1,3,0,5,0,0,9,11,7,12,6,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49628 : Forces 14 118 12 [1,3,0,5,0,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step87705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87706⟩, True.intro⟩, step87707⟩, step87708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49629 : Forces 14 118 12 [1,3,0,5,0,0,9,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26921 : Forces 14 118 11 [1,3,0,5,0,0,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step49624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49625⟩, True.intro⟩, step49626⟩, step49627⟩, True.intro⟩, step49628⟩, True.intro⟩, step49629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14067 : Forces 14 118 10 [1,3,0,5,0,0,9,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step26921
  decide +kernel

theorem step14068 : Forces 14 118 10 [1,3,0,5,0,0,0,9,7,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step14069 : Forces 14 118 10 [1,3,0,5,0,0,0,0,7,9,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step6695 : Forces 14 118 9 [1,3,0,5,0,0,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step14063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14064⟩, True.intro⟩, step14065⟩, step14066⟩, step14067⟩, step14068⟩, True.intro⟩, step14069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3000 : Forces 14 118 8 [1,3,0,5,0,0,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step6688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6689⟩, True.intro⟩, step6690⟩, step6691⟩, step6692⟩, step6693⟩, True.intro⟩, step6694⟩, True.intro⟩, step6695⟩, True.intro⟩
  decide +kernel

theorem step3001 : Forces 14 118 8 [1,3,0,5,0,0,0,0,0,7,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x366b16358a36baa9a2394834518828c2),(1,p 0x366b16358a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step6696 : Forces 14 118 9 [1,3,0,5,0,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa9a2394834518828c2),(2,p 0xdaaaa689e314824418820c2),(2,p 0x2a9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step6697 : Forces 14 118 9 [1,3,8,5,0,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step6698 : Forces 14 118 9 [1,3,0,5,8,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step26922 : Forces 14 118 11 [1,3,0,5,0,8,0,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step26923 : Forces 14 118 11 [1,3,10,5,0,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step26924 : Forces 14 118 11 [1,3,0,5,10,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step26925 : Forces 14 118 11 [1,3,0,5,0,8,10,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step49630 : Forces 14 118 12 [1,3,0,5,0,8,0,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49631 : Forces 14 118 12 [1,3,11,5,0,8,0,10,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step49632 : Forces 14 118 12 [1,3,0,5,11,8,0,10,0,0,6,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step87710 : Forces 14 118 13 [1,3,0,5,0,8,11,10,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87711 : Forces 14 118 13 [1,3,12,5,0,8,11,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87712 : Forces 14 118 13 [1,3,0,5,12,8,11,10,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5c94a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step160706 : Forces 14 118 15 [1,3,0,5,0,8,11,10,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160707 : Forces 14 118 15 [1,3,14,5,0,8,11,10,12,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160708 : Forces 14 118 15 [1,3,0,5,14,8,11,10,12,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step160709 : Forces 14 118 15 [1,3,0,5,0,8,11,10,12,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133319 : Forces 14 118 14 [1,3,0,5,0,8,11,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160707⟩, True.intro⟩, step160708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87713 : Forces 14 118 13 [1,3,0,5,0,8,11,10,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133319
  decide +kernel

theorem step87714 : Forces 14 118 13 [1,3,0,5,0,8,11,10,0,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step49633 : Forces 14 118 12 [1,3,0,5,0,8,11,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87711⟩, True.intro⟩, step87712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87713⟩, step87714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87715 : Forces 14 118 13 [1,3,0,5,0,8,0,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87716 : Forces 14 118 13 [1,3,12,5,0,8,0,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160710 : Forces 14 118 15 [1,3,0,5,12,8,0,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160711 : Forces 14 118 15 [1,3,14,5,12,8,0,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step180749 : Forces 14 118 17 [1,3,0,5,12,8,14,10,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180750 : Forces 14 118 17 [1,3,16,5,12,8,14,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180751 : Forces 14 118 17 [1,3,0,5,12,8,14,10,11,16,6,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step173748 : Forces 14 118 16 [1,3,0,5,12,8,14,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step180749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160712 : Forces 14 118 15 [1,3,0,5,12,8,14,10,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173748
  decide +kernel

theorem step160713 : Forces 14 118 15 [1,3,0,5,12,8,0,10,11,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step133320 : Forces 14 118 14 [1,3,0,5,12,8,0,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160712⟩, True.intro⟩, True.intro⟩, step160713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87717 : Forces 14 118 13 [1,3,0,5,12,8,0,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133320
  decide +kernel

theorem step160714 : Forces 14 118 15 [1,3,0,5,0,8,12,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160715 : Forces 14 118 15 [1,3,14,5,0,8,12,10,11,0,6,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step160716 : Forces 14 118 15 [1,3,0,5,14,8,12,10,11,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step160717 : Forces 14 118 15 [1,3,0,5,0,8,12,10,11,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step133321 : Forces 14 118 14 [1,3,0,5,0,8,12,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160715⟩, True.intro⟩, step160716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87718 : Forces 14 118 13 [1,3,0,5,0,8,12,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133321
  decide +kernel

theorem step87719 : Forces 14 118 13 [1,3,0,5,0,8,0,10,11,12,6,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1524e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49634 : Forces 14 118 12 [1,3,0,5,0,8,0,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step87715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87716⟩, True.intro⟩, step87717⟩, True.intro⟩, step87718⟩, True.intro⟩, True.intro⟩, step87719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49635 : Forces 14 118 12 [1,3,0,5,0,8,0,10,0,11,6,7,2] [] Required := by
  refine priced 9997 [(256,p 0xd9a941524e622414834618830c2),(129,p 0xc94941320e61e394824418820c2),(512,p 0xb94941320e61e394824418820c2),(129,p 0xb94941320e61e314824418820c2),(384,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26926 : Forces 14 118 11 [1,3,0,5,0,8,0,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step49630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49631⟩, True.intro⟩, step49632⟩, True.intro⟩, step49633⟩, True.intro⟩, step49634⟩, step49635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49636 : Forces 14 118 12 [1,3,0,5,0,8,0,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49637 : Forces 14 118 12 [1,3,11,5,0,8,0,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step49638 : Forces 14 118 12 [1,3,0,5,11,8,0,0,10,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step87720 : Forces 14 118 13 [1,3,0,5,0,8,11,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87721 : Forces 14 118 13 [1,3,12,5,0,8,11,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87722 : Forces 14 118 13 [1,3,0,5,12,8,11,0,10,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step160718 : Forces 14 118 15 [1,3,0,5,0,8,11,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160719 : Forces 14 118 15 [1,3,14,5,0,8,11,12,10,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160720 : Forces 14 118 15 [1,3,0,5,14,8,11,12,10,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step160721 : Forces 14 118 15 [1,3,0,5,0,8,11,12,10,14,6,7,2] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133322 : Forces 14 118 14 [1,3,0,5,0,8,11,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160719⟩, True.intro⟩, step160720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87723 : Forces 14 118 13 [1,3,0,5,0,8,11,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133322
  decide +kernel

theorem step87724 : Forces 14 118 13 [1,3,0,5,0,8,11,0,10,12,6,7,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step49639 : Forces 14 118 12 [1,3,0,5,0,8,11,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87721⟩, True.intro⟩, step87722⟩, True.intro⟩, True.intro⟩, step87723⟩, True.intro⟩, step87724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87725 : Forces 14 118 13 [1,3,0,5,0,8,0,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87726 : Forces 14 118 13 [1,3,12,5,0,8,0,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87727 : Forces 14 118 13 [1,3,0,5,12,8,0,11,10,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step160722 : Forces 14 118 15 [1,3,0,5,0,8,12,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160723 : Forces 14 118 15 [1,3,14,5,0,8,12,11,10,0,6,7,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step180752 : Forces 14 118 17 [1,3,0,5,14,8,12,11,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180753 : Forces 14 118 17 [1,3,16,5,14,8,12,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180754 : Forces 14 118 17 [1,3,0,5,14,8,12,11,10,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173749 : Forces 14 118 16 [1,3,0,5,14,8,12,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step180752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160724 : Forces 14 118 15 [1,3,0,5,14,8,12,11,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173749
  decide +kernel

theorem step160725 : Forces 14 118 15 [1,3,0,5,0,8,12,11,10,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step133323 : Forces 14 118 14 [1,3,0,5,0,8,12,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160723⟩, True.intro⟩, step160724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87728 : Forces 14 118 13 [1,3,0,5,0,8,12,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133323
  decide +kernel

theorem step87729 : Forces 14 118 13 [1,3,0,5,0,8,0,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49640 : Forces 14 118 12 [1,3,0,5,0,8,0,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87726⟩, True.intro⟩, step87727⟩, True.intro⟩, step87728⟩, True.intro⟩, True.intro⟩, step87729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49641 : Forces 14 118 12 [1,3,0,5,0,8,0,0,10,11,6,7,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step26927 : Forces 14 118 11 [1,3,0,5,0,8,0,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step49636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49637⟩, True.intro⟩, step49638⟩, True.intro⟩, step49639⟩, step49640⟩, True.intro⟩, step49641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26928 : Forces 14 118 11 [1,3,0,5,0,8,0,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1b55320e61e394824418820c2),(834,p 0x174d120e61e314824418820c2)] ?_
  decide +kernel

theorem step14070 : Forces 14 118 10 [1,3,0,5,0,8,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step26922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26923⟩, True.intro⟩, step26924⟩, True.intro⟩, step26925⟩, step26926⟩, step26927⟩, step26928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6699 : Forces 14 118 9 [1,3,0,5,0,8,0,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14070
  decide +kernel

end Pure14L118

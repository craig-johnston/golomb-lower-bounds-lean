import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40336 : Forces 14 118 11 [1,6,0,9,0,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77387 : Forces 14 118 12 [1,6,10,9,0,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step77388 : Forces 14 118 12 [1,6,10,9,11,8,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step77389 : Forces 14 118 12 [1,6,10,9,0,8,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step125380 : Forces 14 118 13 [1,6,10,9,0,8,0,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step125381 : Forces 14 118 13 [1,6,10,9,12,8,0,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step125382 : Forces 14 118 13 [1,6,10,9,0,8,12,11,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step125383 : Forces 14 118 13 [1,6,10,9,0,8,0,11,4,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step125384 : Forces 14 118 13 [1,6,10,9,0,8,0,11,4,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step77390 : Forces 14 118 12 [1,6,10,9,0,8,0,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125381⟩, True.intro⟩, step125382⟩, True.intro⟩, True.intro⟩, step125383⟩, step125384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77391 : Forces 14 118 12 [1,6,10,9,0,8,0,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x366ad435692aa92730f18a40c51852882942),(185,p 0xd9ab50d5a4aaa49cc3c62902946),(556,p 0x4c739c294a)] ?_
  decide +kernel

theorem step77392 : Forces 14 118 12 [1,6,10,9,0,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40337 : Forces 14 118 11 [1,6,10,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77388⟩, True.intro⟩, step77389⟩, step77390⟩, True.intro⟩, step77391⟩, step77392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77393 : Forces 14 118 12 [1,6,0,9,10,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step77394 : Forces 14 118 12 [1,6,11,9,10,8,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step77395 : Forces 14 118 12 [1,6,0,9,10,8,11,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step77396 : Forces 14 118 12 [1,6,0,9,10,8,0,11,4,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step77397 : Forces 14 118 12 [1,6,0,9,10,8,0,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125385 : Forces 14 118 13 [1,6,0,9,10,8,0,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125386 : Forces 14 118 13 [1,6,12,9,10,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step157001 : Forces 14 118 14 [1,6,0,9,10,8,12,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157002 : Forces 14 118 14 [1,6,13,9,10,8,12,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step179997 : Forces 14 118 16 [1,6,0,9,10,8,12,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step179998 : Forces 14 118 16 [1,6,15,9,10,8,12,13,4,0,11,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step179999 : Forces 14 118 16 [1,6,0,9,10,8,12,13,4,15,11,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step171981 : Forces 14 118 15 [1,6,0,9,10,8,12,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157003 : Forces 14 118 14 [1,6,0,9,10,8,12,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171981
  decide +kernel

theorem step157004 : Forces 14 118 14 [1,6,0,9,10,8,12,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step125387 : Forces 14 118 13 [1,6,0,9,10,8,12,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157003⟩, True.intro⟩, step157004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125388 : Forces 14 118 13 [1,6,0,9,10,8,0,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125389 : Forces 14 118 13 [1,6,0,9,10,8,0,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77398 : Forces 14 118 12 [1,6,0,9,10,8,0,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125387⟩, step125388⟩, True.intro⟩, step125389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40338 : Forces 14 118 11 [1,6,0,9,10,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77395⟩, step77396⟩, True.intro⟩, step77397⟩, step77398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77399 : Forces 14 118 12 [1,6,0,9,0,8,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77400 : Forces 14 118 12 [1,6,11,9,0,8,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step125390 : Forces 14 118 13 [1,6,0,9,11,8,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125391 : Forces 14 118 13 [1,6,12,9,11,8,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157005 : Forces 14 118 14 [1,6,0,9,11,8,10,12,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step157006 : Forces 14 118 14 [1,6,13,9,11,8,10,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step157007 : Forces 14 118 14 [1,6,0,9,11,8,10,12,4,13,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157008 : Forces 14 118 14 [1,6,0,9,11,8,10,12,4,0,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step125392 : Forces 14 118 13 [1,6,0,9,11,8,10,12,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157007⟩, step157008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125393 : Forces 14 118 13 [1,6,0,9,11,8,10,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step157009 : Forces 14 118 14 [1,6,0,9,11,8,10,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157010 : Forces 14 118 14 [1,6,13,9,11,8,10,0,4,0,12,3,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step157011 : Forces 14 118 14 [1,6,0,9,11,8,10,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step157012 : Forces 14 118 14 [1,6,0,9,11,8,10,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125394 : Forces 14 118 13 [1,6,0,9,11,8,10,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157011⟩, True.intro⟩, step157012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77401 : Forces 14 118 12 [1,6,0,9,11,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125392⟩, True.intro⟩, step125393⟩, step125394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125395 : Forces 14 118 13 [1,6,0,9,0,8,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125396 : Forces 14 118 13 [1,6,12,9,0,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125397 : Forces 14 118 13 [1,6,0,9,12,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125398 : Forces 14 118 13 [1,6,0,9,0,8,10,11,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125399 : Forces 14 118 13 [1,6,0,9,0,8,10,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77402 : Forces 14 118 12 [1,6,0,9,0,8,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125396⟩, True.intro⟩, step125397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125398⟩, step125399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77403 : Forces 14 118 12 [1,6,0,9,0,8,10,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(175,p 0x366ad4356936520e290622394834518828c2),(702,p 0x366ad435692a520e29061e394834518828c2),(176,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125400 : Forces 14 118 13 [1,6,0,9,0,8,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125401 : Forces 14 118 13 [1,6,12,9,0,8,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157013 : Forces 14 118 14 [1,6,0,9,12,8,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157014 : Forces 14 118 14 [1,6,13,9,12,8,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step180000 : Forces 14 118 16 [1,6,0,9,12,8,10,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180001 : Forces 14 118 16 [1,6,15,9,12,8,10,13,4,0,11,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step180002 : Forces 14 118 16 [1,6,0,9,12,8,10,13,4,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step171982 : Forces 14 118 15 [1,6,0,9,12,8,10,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157015 : Forces 14 118 14 [1,6,0,9,12,8,10,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171982
  decide +kernel

theorem step157016 : Forces 14 118 14 [1,6,0,9,12,8,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step125402 : Forces 14 118 13 [1,6,0,9,12,8,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157015⟩, True.intro⟩, step157016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125403 : Forces 14 118 13 [1,6,0,9,0,8,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125404 : Forces 14 118 13 [1,6,0,9,0,8,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77404 : Forces 14 118 12 [1,6,0,9,0,8,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125401⟩, True.intro⟩, step125402⟩, True.intro⟩, True.intro⟩, step125403⟩, True.intro⟩, step125404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40339 : Forces 14 118 11 [1,6,0,9,0,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77400⟩, True.intro⟩, step77401⟩, True.intro⟩, True.intro⟩, step77402⟩, True.intro⟩, step77403⟩, step77404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77405 : Forces 14 118 12 [1,6,0,9,0,8,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125405 : Forces 14 118 13 [1,6,11,9,0,8,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step125406 : Forces 14 118 13 [1,6,11,9,12,8,0,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step125407 : Forces 14 118 13 [1,6,11,9,0,8,12,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step125408 : Forces 14 118 13 [1,6,11,9,0,8,0,10,4,12,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step125409 : Forces 14 118 13 [1,6,11,9,0,8,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step77406 : Forces 14 118 12 [1,6,11,9,0,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125406⟩, True.intro⟩, step125407⟩, True.intro⟩, True.intro⟩, step125408⟩, step125409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125410 : Forces 14 118 13 [1,6,0,9,11,8,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step125411 : Forces 14 118 13 [1,6,12,9,11,8,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step125412 : Forces 14 118 13 [1,6,0,9,11,8,12,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125413 : Forces 14 118 13 [1,6,0,9,11,8,0,10,4,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step157017 : Forces 14 118 14 [1,6,0,9,11,8,0,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step157018 : Forces 14 118 14 [1,6,13,9,11,8,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step184427 : Forces 14 118 17 [1,6,0,9,11,8,13,10,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184428 : Forces 14 118 17 [1,6,16,9,11,8,13,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step184429 : Forces 14 118 17 [1,6,0,9,11,8,13,10,4,16,12,3,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step180003 : Forces 14 118 16 [1,6,0,9,11,8,13,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171983 : Forces 14 118 15 [1,6,0,9,11,8,13,10,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step180003
  decide +kernel

theorem step157019 : Forces 14 118 14 [1,6,0,9,11,8,13,10,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step171983
  decide +kernel

theorem step157020 : Forces 14 118 14 [1,6,0,9,11,8,0,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125414 : Forces 14 118 13 [1,6,0,9,11,8,0,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157019⟩, True.intro⟩, True.intro⟩, step157020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77407 : Forces 14 118 12 [1,6,0,9,11,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125412⟩, True.intro⟩, True.intro⟩, step125413⟩, step125414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125415 : Forces 14 118 13 [1,6,0,9,0,8,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125416 : Forces 14 118 13 [1,6,12,9,0,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125417 : Forces 14 118 13 [1,6,0,9,12,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125418 : Forces 14 118 13 [1,6,0,9,0,8,11,10,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step157021 : Forces 14 118 14 [1,6,0,9,0,8,11,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step157022 : Forces 14 118 14 [1,6,13,9,0,8,11,10,4,0,12,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step157023 : Forces 14 118 14 [1,6,0,9,13,8,11,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step157024 : Forces 14 118 14 [1,6,0,9,0,8,11,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125419 : Forces 14 118 13 [1,6,0,9,0,8,11,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157022⟩, True.intro⟩, step157023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77408 : Forces 14 118 12 [1,6,0,9,0,8,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125416⟩, True.intro⟩, step125417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125418⟩, step125419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77409 : Forces 14 118 12 [1,6,0,9,0,8,0,10,4,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step77410 : Forces 14 118 12 [1,6,0,9,0,8,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40340 : Forces 14 118 11 [1,6,0,9,0,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77406⟩, True.intro⟩, step77407⟩, True.intro⟩, step77408⟩, True.intro⟩, True.intro⟩, step77409⟩, step77410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40341 : Forces 14 118 11 [1,6,0,9,0,8,0,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step77411 : Forces 14 118 12 [1,6,0,9,0,8,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77412 : Forces 14 118 12 [1,6,11,9,0,8,0,0,4,0,10,3,2] [] Required := by
  refine priced 10001 [(270,p 0x1b35492a992730f1ca40c51852882942),(541,p 0x6cd524aa649cc3c62902946),(1351,p 0x2a52924d11ce61a2948)] ?_
  decide +kernel

theorem step125420 : Forces 14 118 13 [1,6,0,9,11,8,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125421 : Forces 14 118 13 [1,6,12,9,11,8,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step125422 : Forces 14 118 13 [1,6,0,9,11,8,12,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171984 : Forces 14 118 15 [1,6,0,9,11,8,0,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step171985 : Forces 14 118 15 [1,6,14,9,11,8,0,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step186246 : Forces 14 118 18 [1,6,0,9,11,8,14,12,4,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186247 : Forces 14 118 18 [1,6,17,9,11,8,14,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step186248 : Forces 14 118 18 [1,6,0,9,11,8,14,12,4,17,10,3,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step184430 : Forces 14 118 17 [1,6,0,9,11,8,14,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180004 : Forces 14 118 16 [1,6,0,9,11,8,14,12,4,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step184430
  decide +kernel

theorem step171986 : Forces 14 118 15 [1,6,0,9,11,8,14,12,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180004
  decide +kernel

theorem step171987 : Forces 14 118 15 [1,6,0,9,11,8,0,12,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step157025 : Forces 14 118 14 [1,6,0,9,11,8,0,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171986⟩, True.intro⟩, True.intro⟩, step171987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125423 : Forces 14 118 13 [1,6,0,9,11,8,0,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157025
  decide +kernel

theorem step125424 : Forces 14 118 13 [1,6,0,9,11,8,0,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step77413 : Forces 14 118 12 [1,6,0,9,11,8,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125422⟩, step125423⟩, True.intro⟩, step125424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125425 : Forces 14 118 13 [1,6,0,9,0,8,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125426 : Forces 14 118 13 [1,6,12,9,0,8,11,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step171988 : Forces 14 118 15 [1,6,0,9,12,8,11,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171989 : Forces 14 118 15 [1,6,14,9,12,8,11,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step171990 : Forces 14 118 15 [1,6,0,9,12,8,11,14,4,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step171991 : Forces 14 118 15 [1,6,0,9,12,8,11,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step157026 : Forces 14 118 14 [1,6,0,9,12,8,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171990⟩, True.intro⟩, step171991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125427 : Forces 14 118 13 [1,6,0,9,12,8,11,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157026
  decide +kernel

theorem step171992 : Forces 14 118 15 [1,6,0,9,0,8,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step171993 : Forces 14 118 15 [1,6,14,9,0,8,11,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step171994 : Forces 14 118 15 [1,6,0,9,14,8,11,12,4,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step171995 : Forces 14 118 15 [1,6,0,9,0,8,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step157027 : Forces 14 118 14 [1,6,0,9,0,8,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171993⟩, True.intro⟩, step171994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125428 : Forces 14 118 13 [1,6,0,9,0,8,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157027
  decide +kernel

theorem step125429 : Forces 14 118 13 [1,6,0,9,0,8,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77414 : Forces 14 118 12 [1,6,0,9,0,8,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125426⟩, True.intro⟩, step125427⟩, True.intro⟩, True.intro⟩, step125428⟩, True.intro⟩, step125429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77415 : Forces 14 118 12 [1,6,0,9,0,8,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77416 : Forces 14 118 12 [1,6,0,9,0,8,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40342 : Forces 14 118 11 [1,6,0,9,0,8,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77412⟩, True.intro⟩, step77413⟩, True.intro⟩, step77414⟩, step77415⟩, True.intro⟩, step77416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21629 : Forces 14 118 10 [1,6,0,9,0,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40337⟩, True.intro⟩, step40338⟩, True.intro⟩, step40339⟩, step40340⟩, True.intro⟩, step40341⟩, step40342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40343 : Forces 14 118 11 [1,6,0,0,9,8,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step40344 : Forces 14 118 11 [1,6,10,0,9,8,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step77417 : Forces 14 118 12 [1,6,0,10,9,8,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step77418 : Forces 14 118 12 [1,6,11,10,9,8,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77419 : Forces 14 118 12 [1,6,0,10,9,8,11,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step77420 : Forces 14 118 12 [1,6,0,10,9,8,0,11,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step77421 : Forces 14 118 12 [1,6,0,10,9,8,0,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125430 : Forces 14 118 13 [1,6,0,10,9,8,0,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125431 : Forces 14 118 13 [1,6,12,10,9,8,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step157028 : Forces 14 118 14 [1,6,0,10,9,8,12,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157029 : Forces 14 118 14 [1,6,13,10,9,8,12,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157030 : Forces 14 118 14 [1,6,0,10,9,8,12,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step157031 : Forces 14 118 14 [1,6,0,10,9,8,12,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step125432 : Forces 14 118 13 [1,6,0,10,9,8,12,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157030⟩, True.intro⟩, step157031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125433 : Forces 14 118 13 [1,6,0,10,9,8,0,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125434 : Forces 14 118 13 [1,6,0,10,9,8,0,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77422 : Forces 14 118 12 [1,6,0,10,9,8,0,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125432⟩, step125433⟩, True.intro⟩, step125434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40345 : Forces 14 118 11 [1,6,0,10,9,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77419⟩, step77420⟩, True.intro⟩, step77421⟩, step77422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77423 : Forces 14 118 12 [1,6,0,0,9,8,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77424 : Forces 14 118 12 [1,6,11,0,9,8,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step125435 : Forces 14 118 13 [1,6,0,11,9,8,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125436 : Forces 14 118 13 [1,6,12,11,9,8,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125437 : Forces 14 118 13 [1,6,0,11,9,8,10,12,4,0,0,3,2] [] Required := by
  refine priced 5002 [(349,p 0x6db35491aa40a51c528c3c618830c2),(116,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step125438 : Forces 14 118 13 [1,6,0,11,9,8,10,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125439 : Forces 14 118 13 [1,6,0,11,9,8,10,0,4,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77425 : Forces 14 118 12 [1,6,0,11,9,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125437⟩, True.intro⟩, step125438⟩, step125439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125440 : Forces 14 118 13 [1,6,0,0,9,8,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step125441 : Forces 14 118 13 [1,6,12,0,9,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125442 : Forces 14 118 13 [1,6,0,12,9,8,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125443 : Forces 14 118 13 [1,6,0,0,9,8,10,11,4,12,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125444 : Forces 14 118 13 [1,6,0,0,9,8,10,11,4,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77426 : Forces 14 118 12 [1,6,0,0,9,8,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125441⟩, step125442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125443⟩, step125444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125445 : Forces 14 118 13 [1,6,0,0,9,8,10,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125446 : Forces 14 118 13 [1,6,12,0,9,8,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step125447 : Forces 14 118 13 [1,6,0,12,9,8,10,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125448 : Forces 14 118 13 [1,6,0,0,9,8,10,12,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125449 : Forces 14 118 13 [1,6,0,0,9,8,10,0,4,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77427 : Forces 14 118 12 [1,6,0,0,9,8,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125446⟩, step125447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125448⟩, True.intro⟩, True.intro⟩, step125449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125450 : Forces 14 118 13 [1,6,0,0,9,8,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125451 : Forces 14 118 13 [1,6,12,0,9,8,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157032 : Forces 14 118 14 [1,6,0,12,9,8,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157033 : Forces 14 118 14 [1,6,13,12,9,8,10,0,4,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a),(1,p 0xa5284a10)] ?_
  decide +kernel

theorem step157034 : Forces 14 118 14 [1,6,0,12,9,8,10,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step157035 : Forces 14 118 14 [1,6,0,12,9,8,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step125452 : Forces 14 118 13 [1,6,0,12,9,8,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157034⟩, True.intro⟩, step157035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125453 : Forces 14 118 13 [1,6,0,0,9,8,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125454 : Forces 14 118 13 [1,6,0,0,9,8,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77428 : Forces 14 118 12 [1,6,0,0,9,8,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125451⟩, step125452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125453⟩, True.intro⟩, step125454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40346 : Forces 14 118 11 [1,6,0,0,9,8,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77424⟩, step77425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77426⟩, True.intro⟩, step77427⟩, step77428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77429 : Forces 14 118 12 [1,6,0,0,9,8,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step77430 : Forces 14 118 12 [1,6,11,0,9,8,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77431 : Forces 14 118 12 [1,6,0,11,9,8,0,10,4,0,0,3,2] [] Required := by
  refine priced 9998 [(537,p 0x36d9aa48d520a92730939449c834618830c2),(268,p 0x36d9aa48c520992730939439c834618830c2),(67,p 0x1b294a2239cc1c318818c2),(135,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step125455 : Forces 14 118 13 [1,6,0,0,9,8,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step125456 : Forces 14 118 13 [1,6,12,0,9,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125457 : Forces 14 118 13 [1,6,0,12,9,8,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step125458 : Forces 14 118 13 [1,6,0,0,9,8,11,10,4,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step125459 : Forces 14 118 13 [1,6,0,0,9,8,11,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77432 : Forces 14 118 12 [1,6,0,0,9,8,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125456⟩, step125457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125458⟩, step125459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77433 : Forces 14 118 12 [1,6,0,0,9,8,0,10,4,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77434 : Forces 14 118 12 [1,6,0,0,9,8,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40347 : Forces 14 118 11 [1,6,0,0,9,8,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77430⟩, step77431⟩, True.intro⟩, True.intro⟩, step77432⟩, True.intro⟩, True.intro⟩, step77433⟩, step77434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77435 : Forces 14 118 12 [1,6,0,0,9,8,0,0,4,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step77436 : Forces 14 118 12 [1,6,11,0,9,8,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77437 : Forces 14 118 12 [1,6,0,11,9,8,0,0,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125460 : Forces 14 118 13 [1,6,0,0,9,8,11,0,4,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125461 : Forces 14 118 13 [1,6,12,0,9,8,11,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125462 : Forces 14 118 13 [1,6,0,12,9,8,11,0,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125463 : Forces 14 118 13 [1,6,0,0,9,8,11,12,4,10,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step125464 : Forces 14 118 13 [1,6,0,0,9,8,11,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77438 : Forces 14 118 12 [1,6,0,0,9,8,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step125460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125461⟩, step125462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125463⟩, True.intro⟩, True.intro⟩, step125464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77439 : Forces 14 118 12 [1,6,0,0,9,8,0,11,4,10,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77440 : Forces 14 118 12 [1,6,0,0,9,8,0,0,4,10,11,3,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step40348 : Forces 14 118 11 [1,6,0,0,9,8,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step77435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77436⟩, step77437⟩, True.intro⟩, True.intro⟩, step77438⟩, step77439⟩, True.intro⟩, True.intro⟩, step77440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77441 : Forces 14 118 12 [1,6,0,0,9,8,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step77442 : Forces 14 118 12 [1,6,11,0,9,8,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step125465 : Forces 14 118 13 [1,6,0,11,9,8,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125466 : Forces 14 118 13 [1,6,12,11,9,8,0,0,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a992730839439c8)] ?_
  decide +kernel

theorem step125467 : Forces 14 118 13 [1,6,0,11,9,8,12,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125468 : Forces 14 118 13 [1,6,0,11,9,8,0,12,4,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step125469 : Forces 14 118 13 [1,6,0,11,9,8,0,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step77443 : Forces 14 118 12 [1,6,0,11,9,8,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125467⟩, step125468⟩, True.intro⟩, step125469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125470 : Forces 14 118 13 [1,6,0,0,9,8,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125471 : Forces 14 118 13 [1,6,12,0,9,8,11,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step171996 : Forces 14 118 15 [1,6,0,12,9,8,11,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171997 : Forces 14 118 15 [1,6,14,12,9,8,11,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step171998 : Forces 14 118 15 [1,6,0,12,9,8,11,14,4,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step171999 : Forces 14 118 15 [1,6,0,12,9,8,11,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step157036 : Forces 14 118 14 [1,6,0,12,9,8,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171998⟩, True.intro⟩, step171999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125472 : Forces 14 118 13 [1,6,0,12,9,8,11,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157036
  decide +kernel

theorem step125473 : Forces 14 118 13 [1,6,0,0,9,8,11,12,4,0,10,3,2] [] Required := by
  refine priced 2 [(2,p 0x294a1218c6)] ?_
  decide +kernel

theorem step125474 : Forces 14 118 13 [1,6,0,0,9,8,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step77444 : Forces 14 118 12 [1,6,0,0,9,8,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125471⟩, step125472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125473⟩, True.intro⟩, step125474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77445 : Forces 14 118 12 [1,6,0,0,9,8,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77446 : Forces 14 118 12 [1,6,0,0,9,8,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40349 : Forces 14 118 11 [1,6,0,0,9,8,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77442⟩, step77443⟩, True.intro⟩, True.intro⟩, step77444⟩, step77445⟩, True.intro⟩, step77446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21630 : Forces 14 118 10 [1,6,0,0,9,8,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40344⟩, step40345⟩, True.intro⟩, True.intro⟩, step40346⟩, step40347⟩, True.intro⟩, step40348⟩, step40349⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

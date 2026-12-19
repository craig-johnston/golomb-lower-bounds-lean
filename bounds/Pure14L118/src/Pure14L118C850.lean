import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39058 : Forces 14 118 11 [1,6,0,8,9,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step39059 : Forces 14 118 11 [1,6,10,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step39060 : Forces 14 118 11 [1,6,0,8,9,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step74388 : Forces 14 118 12 [1,6,0,8,9,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step74389 : Forces 14 118 12 [1,6,11,8,9,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step74390 : Forces 14 118 12 [1,6,0,8,9,11,4,10,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step121811 : Forces 14 118 13 [1,6,0,8,9,0,4,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step121812 : Forces 14 118 13 [1,6,12,8,9,0,4,10,11,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa48a520528e4c83143988),(715,p 0x6d9294922398a)] ?_
  decide +kernel

theorem step121813 : Forces 14 118 13 [1,6,0,8,9,12,4,10,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step121814 : Forces 14 118 13 [1,6,0,8,9,0,4,10,11,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step121815 : Forces 14 118 13 [1,6,0,8,9,0,4,10,11,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step74391 : Forces 14 118 12 [1,6,0,8,9,0,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121812⟩, True.intro⟩, True.intro⟩, step121813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121814⟩, step121815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74392 : Forces 14 118 12 [1,6,0,8,9,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46ca4a0524e4c831441882c518828c2),(577,p 0x366ad46ca4a0524e44831439882c518828c2),(192,p 0x366ad454a4a04a4e44831439882c418820c2)] ?_
  decide +kernel

theorem step74393 : Forces 14 118 12 [1,6,0,8,9,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39061 : Forces 14 118 11 [1,6,0,8,9,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74389⟩, True.intro⟩, True.intro⟩, step74390⟩, True.intro⟩, True.intro⟩, step74391⟩, step74392⟩, step74393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74394 : Forces 14 118 12 [1,6,0,8,9,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74395 : Forces 14 118 12 [1,6,11,8,9,0,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step74396 : Forces 14 118 12 [1,6,0,8,9,11,4,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa4952907128309414420834518828c2),(256,p 0x1b6cd524a948389418420a34518828c2),(257,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step121816 : Forces 14 118 13 [1,6,0,8,9,0,4,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step121817 : Forces 14 118 13 [1,6,12,8,9,0,4,11,10,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa48a520528e4c83143988),(715,p 0x6d9294922398a)] ?_
  decide +kernel

theorem step121818 : Forces 14 118 13 [1,6,0,8,9,12,4,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step121819 : Forces 14 118 13 [1,6,0,8,9,0,4,11,10,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step121820 : Forces 14 118 13 [1,6,0,8,9,0,4,11,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step74397 : Forces 14 118 12 [1,6,0,8,9,0,4,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121817⟩, True.intro⟩, True.intro⟩, step121818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121819⟩, step121820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74398 : Forces 14 118 12 [1,6,0,8,9,0,4,0,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step121821 : Forces 14 118 13 [1,6,0,8,9,0,4,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121822 : Forces 14 118 13 [1,6,12,8,9,0,4,0,10,0,11,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step121823 : Forces 14 118 13 [1,6,0,8,9,12,4,0,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121824 : Forces 14 118 13 [1,6,0,8,9,0,4,12,10,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step121825 : Forces 14 118 13 [1,6,0,8,9,0,4,0,10,12,11,3,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step74399 : Forces 14 118 12 [1,6,0,8,9,0,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step121821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121822⟩, True.intro⟩, True.intro⟩, step121823⟩, True.intro⟩, step121824⟩, True.intro⟩, step121825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39062 : Forces 14 118 11 [1,6,0,8,9,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74395⟩, True.intro⟩, True.intro⟩, step74396⟩, True.intro⟩, step74397⟩, True.intro⟩, step74398⟩, step74399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39063 : Forces 14 118 11 [1,6,0,8,9,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step74400 : Forces 14 118 12 [1,6,0,8,9,0,4,0,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74401 : Forces 14 118 12 [1,6,11,8,9,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step74402 : Forces 14 118 12 [1,6,0,8,9,11,4,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step74403 : Forces 14 118 12 [1,6,0,8,9,0,4,11,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step121826 : Forces 14 118 13 [1,6,0,8,9,0,4,0,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121827 : Forces 14 118 13 [1,6,12,8,9,0,4,0,11,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step121828 : Forces 14 118 13 [1,6,0,8,9,12,4,0,11,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step170821 : Forces 14 118 15 [1,6,0,8,9,0,4,12,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170822 : Forces 14 118 15 [1,6,14,8,9,0,4,12,11,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0xa528398c),(1,p 0x5294)] ?_
  decide +kernel

theorem step170823 : Forces 14 118 15 [1,6,0,8,9,14,4,12,11,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step170824 : Forces 14 118 15 [1,6,0,8,9,0,4,12,11,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step155007 : Forces 14 118 14 [1,6,0,8,9,0,4,12,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170822⟩, True.intro⟩, True.intro⟩, step170823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121829 : Forces 14 118 13 [1,6,0,8,9,0,4,12,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155007
  decide +kernel

theorem step121830 : Forces 14 118 13 [1,6,0,8,9,0,4,0,11,12,10,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74404 : Forces 14 118 12 [1,6,0,8,9,0,4,0,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step121826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121827⟩, True.intro⟩, True.intro⟩, step121828⟩, True.intro⟩, step121829⟩, True.intro⟩, step121830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74405 : Forces 14 118 12 [1,6,0,8,9,0,4,0,0,11,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xdaa520e44831439882c518828c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step39064 : Forces 14 118 11 [1,6,0,8,9,0,4,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step74400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74401⟩, True.intro⟩, True.intro⟩, step74402⟩, True.intro⟩, step74403⟩, step74404⟩, step74405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21030 : Forces 14 118 10 [1,6,0,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39059⟩, True.intro⟩, True.intro⟩, step39060⟩, True.intro⟩, step39061⟩, step39062⟩, step39063⟩, step39064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39065 : Forces 14 118 11 [1,6,0,8,0,9,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step39066 : Forces 14 118 11 [1,6,10,8,0,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6d54c941c420c3c62902946),(1,p 0xdaeaa64a0e21061e2948)] ?_
  decide +kernel

theorem step39067 : Forces 14 118 11 [1,6,0,8,10,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step39068 : Forces 14 118 11 [1,6,0,8,0,9,4,10,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step74406 : Forces 14 118 12 [1,6,0,8,0,9,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121831 : Forces 14 118 13 [1,6,11,8,0,9,4,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121832 : Forces 14 118 13 [1,6,11,8,12,9,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step121833 : Forces 14 118 13 [1,6,11,8,0,9,4,12,10,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step170825 : Forces 14 118 15 [1,6,11,8,0,9,4,0,10,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170826 : Forces 14 118 15 [1,6,11,8,14,9,4,0,10,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170827 : Forces 14 118 15 [1,6,11,8,0,9,4,14,10,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step170828 : Forces 14 118 15 [1,6,11,8,0,9,4,0,10,12,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step155008 : Forces 14 118 14 [1,6,11,8,0,9,4,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step170825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170826⟩, True.intro⟩, True.intro⟩, step170827⟩, True.intro⟩, True.intro⟩, step170828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121834 : Forces 14 118 13 [1,6,11,8,0,9,4,0,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155008
  decide +kernel

theorem step121835 : Forces 14 118 13 [1,6,11,8,0,9,4,0,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74407 : Forces 14 118 12 [1,6,11,8,0,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121832⟩, True.intro⟩, True.intro⟩, step121833⟩, True.intro⟩, step121834⟩, step121835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74408 : Forces 14 118 12 [1,6,0,8,11,9,4,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x36d9aa4952907128309414420834518828c2),(257,p 0x36d9aa4952907128308414420834518828c2),(256,p 0x1b6cd524a928389418420a2c418820c2),(513,p 0xdb652924c941c420c24418820c2)] ?_
  decide +kernel

theorem step121836 : Forces 14 118 13 [1,6,0,8,0,9,4,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121837 : Forces 14 118 13 [1,6,12,8,0,9,4,11,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229481e3148),(667,p 0x6d529491e3148)] ?_
  decide +kernel

theorem step121838 : Forces 14 118 13 [1,6,0,8,12,9,4,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step121839 : Forces 14 118 13 [1,6,0,8,0,9,4,11,10,12,0,3,2] [] Required := by
  refine priced 4999 [(128,p 0x366ad435692239482c418820c2),(385,p 0x1b356a22394824418820c2),(256,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121840 : Forces 14 118 13 [1,6,0,8,0,9,4,11,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74409 : Forces 14 118 12 [1,6,0,8,0,9,4,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121837⟩, True.intro⟩, step121838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121839⟩, step121840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121841 : Forces 14 118 13 [1,6,0,8,0,9,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170829 : Forces 14 118 15 [1,6,12,8,0,9,4,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170830 : Forces 14 118 15 [1,6,12,8,14,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step170831 : Forces 14 118 15 [1,6,12,8,0,9,4,14,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step170832 : Forces 14 118 15 [1,6,12,8,0,9,4,0,10,11,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155009 : Forces 14 118 14 [1,6,12,8,0,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170830⟩, True.intro⟩, True.intro⟩, step170831⟩, True.intro⟩, True.intro⟩, step170832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121842 : Forces 14 118 13 [1,6,12,8,0,9,4,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155009
  decide +kernel

theorem step121843 : Forces 14 118 13 [1,6,0,8,12,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step121844 : Forces 14 118 13 [1,6,0,8,0,9,4,12,10,11,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121845 : Forces 14 118 13 [1,6,0,8,0,9,4,0,10,11,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74410 : Forces 14 118 12 [1,6,0,8,0,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step121841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121842⟩, True.intro⟩, step121843⟩, True.intro⟩, True.intro⟩, step121844⟩, True.intro⟩, True.intro⟩, step121845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121846 : Forces 14 118 13 [1,6,0,8,0,9,4,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121847 : Forces 14 118 13 [1,6,12,8,0,9,4,0,10,0,11,3,2] [] Required := by
  refine priced 10001 [(667,p 0x3652924c941c420c3c72902946),(1333,p 0x1b2949264a0e21061e2948)] ?_
  decide +kernel

theorem step121848 : Forces 14 118 13 [1,6,0,8,12,9,4,0,10,0,11,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd524a928389418420a2c418820c2),(1053,p 0x3652924c941c420c24418820c2),(526,p 0x4210)] ?_
  decide +kernel

theorem step121849 : Forces 14 118 13 [1,6,0,8,0,9,4,12,10,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step121850 : Forces 14 118 13 [1,6,0,8,0,9,4,0,10,12,11,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74411 : Forces 14 118 12 [1,6,0,8,0,9,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step121846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121847⟩, True.intro⟩, step121848⟩, True.intro⟩, True.intro⟩, step121849⟩, True.intro⟩, step121850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39069 : Forces 14 118 11 [1,6,0,8,0,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74407⟩, True.intro⟩, step74408⟩, True.intro⟩, True.intro⟩, step74409⟩, True.intro⟩, step74410⟩, step74411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74412 : Forces 14 118 12 [1,6,0,8,0,9,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121851 : Forces 14 118 13 [1,6,11,8,0,9,4,0,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step121852 : Forces 14 118 13 [1,6,11,8,12,9,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step121853 : Forces 14 118 13 [1,6,11,8,0,9,4,12,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step170833 : Forces 14 118 15 [1,6,11,8,0,9,4,0,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170834 : Forces 14 118 15 [1,6,11,8,14,9,4,0,12,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170835 : Forces 14 118 15 [1,6,11,8,0,9,4,14,12,10,0,3,2] [] Required := by
  refine collision 0 4 7 9 26 ?_
  decide +kernel

theorem step170836 : Forces 14 118 15 [1,6,11,8,0,9,4,0,12,10,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step155010 : Forces 14 118 14 [1,6,11,8,0,9,4,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step170833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170834⟩, True.intro⟩, True.intro⟩, step170835⟩, True.intro⟩, True.intro⟩, step170836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121854 : Forces 14 118 13 [1,6,11,8,0,9,4,0,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155010
  decide +kernel

theorem step121855 : Forces 14 118 13 [1,6,11,8,0,9,4,0,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74413 : Forces 14 118 12 [1,6,11,8,0,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121852⟩, True.intro⟩, True.intro⟩, step121853⟩, step121854⟩, True.intro⟩, step121855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74414 : Forces 14 118 12 [1,6,0,8,11,9,4,0,0,10,0,3,2] [] Required := by
  refine priced 9999 [(193,p 0x366ad46d52907128308414420834518828c2),(290,p 0x1b356a36a948389418420a34518828c2),(193,p 0x1b356a36a948389418420a2c418820c2),(49,p 0xd9ab51b54941c420c2c418820c2),(531,p 0xd9ab51554941c420c24418820c2),(48,p 0xd9ab5154c941c420c24418820c2)] ?_
  decide +kernel

theorem step74415 : Forces 14 118 12 [1,6,0,8,0,9,4,11,0,10,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step121856 : Forces 14 118 13 [1,6,0,8,0,9,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170837 : Forces 14 118 15 [1,6,12,8,0,9,4,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170838 : Forces 14 118 15 [1,6,12,8,14,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step170839 : Forces 14 118 15 [1,6,12,8,0,9,4,14,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step170840 : Forces 14 118 15 [1,6,12,8,0,9,4,0,11,10,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155011 : Forces 14 118 14 [1,6,12,8,0,9,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170838⟩, True.intro⟩, True.intro⟩, step170839⟩, True.intro⟩, True.intro⟩, step170840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121857 : Forces 14 118 13 [1,6,12,8,0,9,4,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step155011
  decide +kernel

theorem step121858 : Forces 14 118 13 [1,6,0,8,12,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step121859 : Forces 14 118 13 [1,6,0,8,0,9,4,12,11,10,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121860 : Forces 14 118 13 [1,6,0,8,0,9,4,0,11,10,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74416 : Forces 14 118 12 [1,6,0,8,0,9,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step121856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121857⟩, True.intro⟩, step121858⟩, True.intro⟩, True.intro⟩, step121859⟩, True.intro⟩, True.intro⟩, step121860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74417 : Forces 14 118 12 [1,6,0,8,0,9,4,0,0,10,11,3,2] [] Required := by
  refine priced 10002 [(208,p 0xdaa520e250622394824418820c2),(625,p 0xcaa4a0e21061e394824418820c2),(209,p 0xaaa4a0e21061e314824418820c2),(625,p 0xaa6420e21061e314824418820c2),(625,p 0x4c8420294a)] ?_
  decide +kernel

theorem step39070 : Forces 14 118 11 [1,6,0,8,0,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74413⟩, True.intro⟩, step74414⟩, True.intro⟩, True.intro⟩, step74415⟩, step74416⟩, True.intro⟩, step74417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39071 : Forces 14 118 11 [1,6,0,8,0,9,4,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21031 : Forces 14 118 10 [1,6,0,8,0,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39066⟩, True.intro⟩, step39067⟩, True.intro⟩, True.intro⟩, step39068⟩, step39069⟩, step39070⟩, step39071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39072 : Forces 14 118 11 [1,6,0,8,0,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step39073 : Forces 14 118 11 [1,6,10,8,0,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step74418 : Forces 14 118 12 [1,6,0,8,10,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step74419 : Forces 14 118 12 [1,6,11,8,10,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step74420 : Forces 14 118 12 [1,6,0,8,10,11,4,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step121861 : Forces 14 118 13 [1,6,0,8,10,0,4,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step121862 : Forces 14 118 13 [1,6,12,8,10,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step121863 : Forces 14 118 13 [1,6,0,8,10,12,4,9,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step121864 : Forces 14 118 13 [1,6,0,8,10,0,4,9,11,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step170841 : Forces 14 118 15 [1,6,0,8,10,0,4,9,11,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170842 : Forces 14 118 15 [1,6,14,8,10,0,4,9,11,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step170843 : Forces 14 118 15 [1,6,0,8,10,14,4,9,11,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step170844 : Forces 14 118 15 [1,6,0,8,10,0,4,9,11,14,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step155012 : Forces 14 118 14 [1,6,0,8,10,0,4,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step170841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170842⟩, True.intro⟩, True.intro⟩, step170843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121865 : Forces 14 118 13 [1,6,0,8,10,0,4,9,11,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155012
  decide +kernel

theorem step74421 : Forces 14 118 12 [1,6,0,8,10,0,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121862⟩, True.intro⟩, True.intro⟩, step121863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121864⟩, step121865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121866 : Forces 14 118 13 [1,6,0,8,10,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step121867 : Forces 14 118 13 [1,6,12,8,10,0,4,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121868 : Forces 14 118 13 [1,6,0,8,10,12,4,9,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step121869 : Forces 14 118 13 [1,6,0,8,10,0,4,9,12,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step170845 : Forces 14 118 15 [1,6,0,8,10,0,4,9,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170846 : Forces 14 118 15 [1,6,14,8,10,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 1 4 9 13 28 ?_
  decide +kernel

theorem step170847 : Forces 14 118 15 [1,6,0,8,10,14,4,9,0,11,12,3,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step170848 : Forces 14 118 15 [1,6,0,8,10,0,4,9,14,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step155013 : Forces 14 118 14 [1,6,0,8,10,0,4,9,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step170845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170846⟩, True.intro⟩, True.intro⟩, step170847⟩, True.intro⟩, True.intro⟩, step170848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121870 : Forces 14 118 13 [1,6,0,8,10,0,4,9,0,11,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155013
  decide +kernel

theorem step74422 : Forces 14 118 12 [1,6,0,8,10,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121867⟩, True.intro⟩, True.intro⟩, step121868⟩, True.intro⟩, True.intro⟩, step121869⟩, True.intro⟩, step121870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121871 : Forces 14 118 13 [1,6,0,8,10,0,4,9,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step121872 : Forces 14 118 13 [1,6,12,8,10,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121873 : Forces 14 118 13 [1,6,0,8,10,12,4,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step179341 : Forces 14 118 16 [1,6,0,8,10,0,4,9,12,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179342 : Forces 14 118 16 [1,6,15,8,10,0,4,9,12,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step179343 : Forces 14 118 16 [1,6,0,8,10,15,4,9,12,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step186077 : Forces 14 118 18 [1,6,0,8,10,0,4,9,12,15,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186078 : Forces 14 118 18 [1,6,17,8,10,0,4,9,12,15,11,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step186079 : Forces 14 118 18 [1,6,0,8,10,17,4,9,12,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step184177 : Forces 14 118 17 [1,6,0,8,10,0,4,9,12,15,11,3,2] [] Required := by
  refine splitGap ?_ step186077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186078⟩, True.intro⟩, True.intro⟩, step186079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179344 : Forces 14 118 16 [1,6,0,8,10,0,4,9,12,15,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184177
  decide +kernel

theorem step170849 : Forces 14 118 15 [1,6,0,8,10,0,4,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step179341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179342⟩, True.intro⟩, True.intro⟩, step179343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155014 : Forces 14 118 14 [1,6,0,8,10,0,4,9,12,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170849
  decide +kernel

theorem step121874 : Forces 14 118 13 [1,6,0,8,10,0,4,9,12,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155014
  decide +kernel

theorem step179345 : Forces 14 118 16 [1,6,0,8,10,0,4,9,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179346 : Forces 14 118 16 [1,6,15,8,10,0,4,9,0,12,11,3,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step179347 : Forces 14 118 16 [1,6,0,8,10,15,4,9,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step179348 : Forces 14 118 16 [1,6,0,8,10,0,4,9,15,12,11,3,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step170850 : Forces 14 118 15 [1,6,0,8,10,0,4,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179346⟩, True.intro⟩, True.intro⟩, step179347⟩, True.intro⟩, True.intro⟩, step179348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155015 : Forces 14 118 14 [1,6,0,8,10,0,4,9,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170850
  decide +kernel

theorem step121875 : Forces 14 118 13 [1,6,0,8,10,0,4,9,0,12,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155015
  decide +kernel

theorem step74423 : Forces 14 118 12 [1,6,0,8,10,0,4,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step121871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121872⟩, True.intro⟩, True.intro⟩, step121873⟩, True.intro⟩, True.intro⟩, step121874⟩, step121875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39074 : Forces 14 118 11 [1,6,0,8,10,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74419⟩, True.intro⟩, True.intro⟩, step74420⟩, True.intro⟩, True.intro⟩, step74421⟩, step74422⟩, step74423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74424 : Forces 14 118 12 [1,6,0,8,0,10,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step74425 : Forces 14 118 12 [1,6,11,8,0,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36daa4a5025271e3148),(1,p 0x36baa4a5025271e3148),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step74426 : Forces 14 118 12 [1,6,0,8,11,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step121876 : Forces 14 118 13 [1,6,0,8,0,10,4,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121877 : Forces 14 118 13 [1,6,12,8,0,10,4,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step121878 : Forces 14 118 13 [1,6,0,8,12,10,4,9,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step121879 : Forces 14 118 13 [1,6,0,8,0,10,4,9,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step121880 : Forces 14 118 13 [1,6,0,8,0,10,4,9,11,0,12,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b29491e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step74427 : Forces 14 118 12 [1,6,0,8,0,10,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121877⟩, True.intro⟩, step121878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121879⟩, step121880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74428 : Forces 14 118 12 [1,6,0,8,0,10,4,9,0,11,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step74429 : Forces 14 118 12 [1,6,0,8,0,10,4,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39075 : Forces 14 118 11 [1,6,0,8,0,10,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74425⟩, True.intro⟩, step74426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74427⟩, step74428⟩, step74429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74430 : Forces 14 118 12 [1,6,0,8,0,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step74431 : Forces 14 118 12 [1,6,11,8,0,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step74432 : Forces 14 118 12 [1,6,0,8,11,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step121881 : Forces 14 118 13 [1,6,0,8,0,11,4,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121882 : Forces 14 118 13 [1,6,12,8,0,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step121883 : Forces 14 118 13 [1,6,0,8,12,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step121884 : Forces 14 118 13 [1,6,0,8,0,11,4,9,10,12,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121885 : Forces 14 118 13 [1,6,0,8,0,11,4,9,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74433 : Forces 14 118 12 [1,6,0,8,0,11,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121882⟩, True.intro⟩, step121883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121884⟩, step121885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74434 : Forces 14 118 12 [1,6,0,8,0,0,4,9,10,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a49a239482c518828c2),(1,p 0xd9ab50b5a499e31482c418820c2)] ?_
  decide +kernel

theorem step121886 : Forces 14 118 13 [1,6,0,8,0,0,4,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step121887 : Forces 14 118 13 [1,6,12,8,0,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step179349 : Forces 14 118 16 [1,6,0,8,12,0,4,9,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179350 : Forces 14 118 16 [1,6,15,8,12,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step179351 : Forces 14 118 16 [1,6,0,8,12,15,4,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179352 : Forces 14 118 16 [1,6,0,8,12,0,4,9,10,15,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step170851 : Forces 14 118 15 [1,6,0,8,12,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step179349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179350⟩, True.intro⟩, True.intro⟩, step179351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155016 : Forces 14 118 14 [1,6,0,8,12,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170851
  decide +kernel

theorem step121888 : Forces 14 118 13 [1,6,0,8,12,0,4,9,10,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155016
  decide +kernel

theorem step121889 : Forces 14 118 13 [1,6,0,8,0,12,4,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121890 : Forces 14 118 13 [1,6,0,8,0,0,4,9,10,12,11,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step74435 : Forces 14 118 12 [1,6,0,8,0,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step121886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121887⟩, True.intro⟩, step121888⟩, step121889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39076 : Forces 14 118 11 [1,6,0,8,0,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74431⟩, True.intro⟩, step74432⟩, step74433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74434⟩, step74435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74436 : Forces 14 118 12 [1,6,0,8,0,0,4,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step74437 : Forces 14 118 12 [1,6,11,8,0,0,4,9,0,10,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step121891 : Forces 14 118 13 [1,6,0,8,11,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step121892 : Forces 14 118 13 [1,6,12,8,11,0,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step121893 : Forces 14 118 13 [1,6,0,8,11,12,4,9,0,10,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step121894 : Forces 14 118 13 [1,6,0,8,11,0,4,9,12,10,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step170852 : Forces 14 118 15 [1,6,0,8,11,0,4,9,0,10,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170853 : Forces 14 118 15 [1,6,14,8,11,0,4,9,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step170854 : Forces 14 118 15 [1,6,0,8,11,14,4,9,0,10,12,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step170855 : Forces 14 118 15 [1,6,0,8,11,0,4,9,14,10,12,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step155017 : Forces 14 118 14 [1,6,0,8,11,0,4,9,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step170852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170853⟩, True.intro⟩, True.intro⟩, step170854⟩, True.intro⟩, True.intro⟩, step170855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121895 : Forces 14 118 13 [1,6,0,8,11,0,4,9,0,10,12,3,2] [] Required := by
  refine advance 6 8 ?_ step155017
  decide +kernel

theorem step74438 : Forces 14 118 12 [1,6,0,8,11,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121892⟩, True.intro⟩, True.intro⟩, step121893⟩, True.intro⟩, True.intro⟩, step121894⟩, True.intro⟩, step121895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74439 : Forces 14 118 12 [1,6,0,8,0,11,4,9,0,10,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step74440 : Forces 14 118 12 [1,6,0,8,0,0,4,9,11,10,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step121896 : Forces 14 118 13 [1,6,0,8,0,0,4,9,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step121897 : Forces 14 118 13 [1,6,12,8,0,0,4,9,0,10,11,3,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step179353 : Forces 14 118 16 [1,6,0,8,12,0,4,9,0,10,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179354 : Forces 14 118 16 [1,6,15,8,12,0,4,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step186080 : Forces 14 118 18 [1,6,0,8,12,15,4,9,0,10,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step186081 : Forces 14 118 18 [1,6,17,8,12,15,4,9,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 24 ?_
  decide +kernel

theorem step186082 : Forces 14 118 18 [1,6,0,8,12,15,4,9,17,10,11,3,2] [] Required := by
  refine collision 7 9 9 13 26 ?_
  decide +kernel

theorem step184178 : Forces 14 118 17 [1,6,0,8,12,15,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step186080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179355 : Forces 14 118 16 [1,6,0,8,12,15,4,9,0,10,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184178
  decide +kernel

theorem step179356 : Forces 14 118 16 [1,6,0,8,12,0,4,9,15,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step170856 : Forces 14 118 15 [1,6,0,8,12,0,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step179353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179354⟩, True.intro⟩, True.intro⟩, step179355⟩, True.intro⟩, True.intro⟩, step179356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155018 : Forces 14 118 14 [1,6,0,8,12,0,4,9,0,10,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170856
  decide +kernel

theorem step121898 : Forces 14 118 13 [1,6,0,8,12,0,4,9,0,10,11,3,2] [] Required := by
  refine advance 6 8 ?_ step155018
  decide +kernel

theorem step121899 : Forces 14 118 13 [1,6,0,8,0,12,4,9,0,10,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121900 : Forces 14 118 13 [1,6,0,8,0,0,4,9,12,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step74441 : Forces 14 118 12 [1,6,0,8,0,0,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step121896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121897⟩, True.intro⟩, step121898⟩, step121899⟩, True.intro⟩, True.intro⟩, step121900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39077 : Forces 14 118 11 [1,6,0,8,0,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74437⟩, True.intro⟩, step74438⟩, step74439⟩, True.intro⟩, True.intro⟩, step74440⟩, True.intro⟩, step74441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39078 : Forces 14 118 11 [1,6,0,8,0,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21032 : Forces 14 118 10 [1,6,0,8,0,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39073⟩, True.intro⟩, step39074⟩, step39075⟩, True.intro⟩, True.intro⟩, step39076⟩, step39077⟩, step39078⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

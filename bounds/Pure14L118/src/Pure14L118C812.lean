import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38422 : Forces 14 118 11 [1,6,0,8,0,4,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38423 : Forces 14 118 11 [1,6,10,8,0,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2aa6420e21061e3148),(1,p 0xdaaaa6420e21061a2948),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step38424 : Forces 14 118 11 [1,6,0,8,10,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step38425 : Forces 14 118 11 [1,6,0,8,0,4,9,10,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step72819 : Forces 14 118 12 [1,6,0,8,0,4,9,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step119904 : Forces 14 118 13 [1,6,11,8,0,4,9,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step119905 : Forces 14 118 13 [1,6,11,8,12,4,9,0,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step119906 : Forces 14 118 13 [1,6,11,8,0,4,9,12,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step170182 : Forces 14 118 15 [1,6,11,8,0,4,9,0,10,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170183 : Forces 14 118 15 [1,6,11,8,14,4,9,0,10,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step178945 : Forces 14 118 16 [1,6,11,8,0,4,9,14,10,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step178946 : Forces 14 118 16 [1,6,11,8,15,4,9,14,10,12,0,3,2] [] Required := by
  refine collision 3 7 7 10 36 ?_
  decide +kernel

theorem step178947 : Forces 14 118 16 [1,6,11,8,0,4,9,14,10,12,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170184 : Forces 14 118 15 [1,6,11,8,0,4,9,14,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step178945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170185 : Forces 14 118 15 [1,6,11,8,0,4,9,0,10,12,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step153848 : Forces 14 118 14 [1,6,11,8,0,4,9,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step170182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170183⟩, True.intro⟩, True.intro⟩, step170184⟩, True.intro⟩, True.intro⟩, step170185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119907 : Forces 14 118 13 [1,6,11,8,0,4,9,0,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153848
  decide +kernel

theorem step119908 : Forces 14 118 13 [1,6,11,8,0,4,9,0,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72820 : Forces 14 118 12 [1,6,11,8,0,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119905⟩, True.intro⟩, True.intro⟩, step119906⟩, True.intro⟩, step119907⟩, step119908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72821 : Forces 14 118 12 [1,6,0,8,11,4,9,0,10,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b6cc524a928389418420a34418820c2)] ?_
  decide +kernel

theorem step119909 : Forces 14 118 13 [1,6,0,8,0,4,9,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step119910 : Forces 14 118 13 [1,6,12,8,0,4,9,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step119911 : Forces 14 118 13 [1,6,0,8,12,4,9,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step170186 : Forces 14 118 15 [1,6,0,8,0,4,9,11,10,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170187 : Forces 14 118 15 [1,6,14,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step170188 : Forces 14 118 15 [1,6,0,8,14,4,9,11,10,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170189 : Forces 14 118 15 [1,6,0,8,0,4,9,11,10,12,14,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step153849 : Forces 14 118 14 [1,6,0,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step170186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170187⟩, True.intro⟩, step170188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119912 : Forces 14 118 13 [1,6,0,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153849
  decide +kernel

theorem step170190 : Forces 14 118 15 [1,6,0,8,0,4,9,11,10,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170191 : Forces 14 118 15 [1,6,14,8,0,4,9,11,10,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step170192 : Forces 14 118 15 [1,6,0,8,14,4,9,11,10,0,12,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cb524529024418820c2),(834,p 0x36529224418820c2)] ?_
  decide +kernel

theorem step170193 : Forces 14 118 15 [1,6,0,8,0,4,9,11,10,14,12,3,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step153850 : Forces 14 118 14 [1,6,0,8,0,4,9,11,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step170190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170191⟩, True.intro⟩, step170192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119913 : Forces 14 118 13 [1,6,0,8,0,4,9,11,10,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step153850
  decide +kernel

theorem step72822 : Forces 14 118 12 [1,6,0,8,0,4,9,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119910⟩, True.intro⟩, step119911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119912⟩, step119913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119914 : Forces 14 118 13 [1,6,0,8,0,4,9,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170194 : Forces 14 118 15 [1,6,12,8,0,4,9,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170195 : Forces 14 118 15 [1,6,12,8,14,4,9,0,10,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step170196 : Forces 14 118 15 [1,6,12,8,0,4,9,14,10,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step170197 : Forces 14 118 15 [1,6,12,8,0,4,9,0,10,11,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153851 : Forces 14 118 14 [1,6,12,8,0,4,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170195⟩, True.intro⟩, True.intro⟩, step170196⟩, True.intro⟩, True.intro⟩, step170197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119915 : Forces 14 118 13 [1,6,12,8,0,4,9,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153851
  decide +kernel

theorem step119916 : Forces 14 118 13 [1,6,0,8,12,4,9,0,10,11,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step119917 : Forces 14 118 13 [1,6,0,8,0,4,9,12,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119918 : Forces 14 118 13 [1,6,0,8,0,4,9,0,10,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step72823 : Forces 14 118 12 [1,6,0,8,0,4,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119915⟩, True.intro⟩, step119916⟩, True.intro⟩, True.intro⟩, step119917⟩, True.intro⟩, True.intro⟩, step119918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119919 : Forces 14 118 13 [1,6,0,8,0,4,9,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step119920 : Forces 14 118 13 [1,6,12,8,0,4,9,0,10,0,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step119921 : Forces 14 118 13 [1,6,0,8,12,4,9,0,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step178948 : Forces 14 118 16 [1,6,0,8,0,4,9,12,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178949 : Forces 14 118 16 [1,6,15,8,0,4,9,12,10,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step186008 : Forces 14 118 18 [1,6,0,8,15,4,9,12,10,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186009 : Forces 14 118 18 [1,6,17,8,15,4,9,12,10,0,11,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step186010 : Forces 14 118 18 [1,6,0,8,15,4,9,12,10,17,11,3,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step184011 : Forces 14 118 17 [1,6,0,8,15,4,9,12,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step186008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178950 : Forces 14 118 16 [1,6,0,8,15,4,9,12,10,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184011
  decide +kernel

theorem step178951 : Forces 14 118 16 [1,6,0,8,0,4,9,12,10,15,11,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step170198 : Forces 14 118 15 [1,6,0,8,0,4,9,12,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step178948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178949⟩, True.intro⟩, step178950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153852 : Forces 14 118 14 [1,6,0,8,0,4,9,12,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170198
  decide +kernel

theorem step119922 : Forces 14 118 13 [1,6,0,8,0,4,9,12,10,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step153852
  decide +kernel

theorem step119923 : Forces 14 118 13 [1,6,0,8,0,4,9,0,10,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step72824 : Forces 14 118 12 [1,6,0,8,0,4,9,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step119919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119920⟩, True.intro⟩, step119921⟩, True.intro⟩, True.intro⟩, step119922⟩, True.intro⟩, step119923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38426 : Forces 14 118 11 [1,6,0,8,0,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72820⟩, True.intro⟩, step72821⟩, True.intro⟩, True.intro⟩, step72822⟩, True.intro⟩, step72823⟩, step72824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72825 : Forces 14 118 12 [1,6,0,8,0,4,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step72826 : Forces 14 118 12 [1,6,11,8,0,4,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(227,p 0x366ad46d529071483111ca40e51862883142),(1137,p 0x6cd5a8aaa4a0e21061e3148),(227,p 0x6cc5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step72827 : Forces 14 118 12 [1,6,0,8,11,4,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step119924 : Forces 14 118 13 [1,6,0,8,0,4,9,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step119925 : Forces 14 118 13 [1,6,12,8,0,4,9,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step119926 : Forces 14 118 13 [1,6,0,8,12,4,9,11,0,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step170199 : Forces 14 118 15 [1,6,0,8,0,4,9,11,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170200 : Forces 14 118 15 [1,6,14,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step170201 : Forces 14 118 15 [1,6,0,8,14,4,9,11,12,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step170202 : Forces 14 118 15 [1,6,0,8,0,4,9,11,12,10,14,3,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step153853 : Forces 14 118 14 [1,6,0,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step170199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170200⟩, True.intro⟩, step170201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119927 : Forces 14 118 13 [1,6,0,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153853
  decide +kernel

theorem step119928 : Forces 14 118 13 [1,6,0,8,0,4,9,11,0,10,12,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6ca4a04a4e252622394824418820c2),(909,p 0x2a525025271e314824418820c2),(454,p 0x1525281e314824318818c2)] ?_
  decide +kernel

theorem step72828 : Forces 14 118 12 [1,6,0,8,0,4,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119925⟩, True.intro⟩, step119926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119927⟩, True.intro⟩, step119928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119929 : Forces 14 118 13 [1,6,0,8,0,4,9,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step170203 : Forces 14 118 15 [1,6,12,8,0,4,9,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170204 : Forces 14 118 15 [1,6,12,8,14,4,9,0,11,10,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step170205 : Forces 14 118 15 [1,6,12,8,0,4,9,14,11,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step170206 : Forces 14 118 15 [1,6,12,8,0,4,9,0,11,10,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153854 : Forces 14 118 14 [1,6,12,8,0,4,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170204⟩, True.intro⟩, True.intro⟩, step170205⟩, True.intro⟩, True.intro⟩, step170206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119930 : Forces 14 118 13 [1,6,12,8,0,4,9,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153854
  decide +kernel

theorem step119931 : Forces 14 118 13 [1,6,0,8,12,4,9,0,11,10,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step119932 : Forces 14 118 13 [1,6,0,8,0,4,9,12,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119933 : Forces 14 118 13 [1,6,0,8,0,4,9,0,11,10,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step72829 : Forces 14 118 12 [1,6,0,8,0,4,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119930⟩, True.intro⟩, step119931⟩, True.intro⟩, True.intro⟩, step119932⟩, True.intro⟩, True.intro⟩, step119933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72830 : Forces 14 118 12 [1,6,0,8,0,4,9,0,0,10,11,3,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step38427 : Forces 14 118 11 [1,6,0,8,0,4,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72826⟩, True.intro⟩, step72827⟩, True.intro⟩, True.intro⟩, step72828⟩, step72829⟩, True.intro⟩, step72830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38428 : Forces 14 118 11 [1,6,0,8,0,4,9,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step20708 : Forces 14 118 10 [1,6,0,8,0,4,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38423⟩, True.intro⟩, step38424⟩, True.intro⟩, True.intro⟩, step38425⟩, step38426⟩, step38427⟩, step38428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38429 : Forces 14 118 11 [1,6,0,8,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step38430 : Forces 14 118 11 [1,6,10,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2a94941120e61a3148),(1,p 0xdaaa92941120e61a3148),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step38431 : Forces 14 118 11 [1,6,0,8,10,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730939441c834618830c2),(1,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step72831 : Forces 14 118 12 [1,6,0,8,0,4,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step72832 : Forces 14 118 12 [1,6,11,8,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step72833 : Forces 14 118 12 [1,6,0,8,11,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step119934 : Forces 14 118 13 [1,6,0,8,0,4,10,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step119935 : Forces 14 118 13 [1,6,12,8,0,4,10,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step119936 : Forces 14 118 13 [1,6,0,8,12,4,10,9,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step119937 : Forces 14 118 13 [1,6,0,8,0,4,10,9,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step153855 : Forces 14 118 14 [1,6,0,8,0,4,10,9,11,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step153856 : Forces 14 118 14 [1,6,13,8,0,4,10,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step153857 : Forces 14 118 14 [1,6,0,8,13,4,10,9,11,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step153858 : Forces 14 118 14 [1,6,0,8,0,4,10,9,11,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step119938 : Forces 14 118 13 [1,6,0,8,0,4,10,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step153855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153856⟩, True.intro⟩, step153857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72834 : Forces 14 118 12 [1,6,0,8,0,4,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119935⟩, True.intro⟩, step119936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119937⟩, step119938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119939 : Forces 14 118 13 [1,6,0,8,0,4,10,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step119940 : Forces 14 118 13 [1,6,12,8,0,4,10,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step119941 : Forces 14 118 13 [1,6,0,8,12,4,10,9,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step119942 : Forces 14 118 13 [1,6,0,8,0,4,10,9,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step119943 : Forces 14 118 13 [1,6,0,8,0,4,10,9,0,11,12,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step72835 : Forces 14 118 12 [1,6,0,8,0,4,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119940⟩, True.intro⟩, step119941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119942⟩, True.intro⟩, step119943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72836 : Forces 14 118 12 [1,6,0,8,0,4,10,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38432 : Forces 14 118 11 [1,6,0,8,0,4,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72832⟩, True.intro⟩, step72833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72834⟩, step72835⟩, step72836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72837 : Forces 14 118 12 [1,6,0,8,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step72838 : Forces 14 118 12 [1,6,11,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step72839 : Forces 14 118 12 [1,6,0,8,11,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step119944 : Forces 14 118 13 [1,6,0,8,0,4,11,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step119945 : Forces 14 118 13 [1,6,12,8,0,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step119946 : Forces 14 118 13 [1,6,0,8,12,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step119947 : Forces 14 118 13 [1,6,0,8,0,4,11,9,10,12,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step119948 : Forces 14 118 13 [1,6,0,8,0,4,11,9,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step72840 : Forces 14 118 12 [1,6,0,8,0,4,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119945⟩, True.intro⟩, step119946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119947⟩, step119948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119949 : Forces 14 118 13 [1,6,0,8,0,4,0,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step119950 : Forces 14 118 13 [1,6,12,8,0,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step119951 : Forces 14 118 13 [1,6,0,8,12,4,0,9,10,11,0,3,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step119952 : Forces 14 118 13 [1,6,0,8,0,4,12,9,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119953 : Forces 14 118 13 [1,6,0,8,0,4,0,9,10,11,12,3,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step72841 : Forces 14 118 12 [1,6,0,8,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119950⟩, True.intro⟩, step119951⟩, True.intro⟩, step119952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119954 : Forces 14 118 13 [1,6,0,8,0,4,0,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step119955 : Forces 14 118 13 [1,6,12,8,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step119956 : Forces 14 118 13 [1,6,0,8,12,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119957 : Forces 14 118 13 [1,6,0,8,0,4,12,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step119958 : Forces 14 118 13 [1,6,0,8,0,4,0,9,10,12,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step72842 : Forces 14 118 12 [1,6,0,8,0,4,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step119954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119955⟩, True.intro⟩, step119956⟩, True.intro⟩, step119957⟩, True.intro⟩, True.intro⟩, step119958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38433 : Forces 14 118 11 [1,6,0,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72838⟩, True.intro⟩, step72839⟩, True.intro⟩, step72840⟩, True.intro⟩, True.intro⟩, step72841⟩, step72842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72843 : Forces 14 118 12 [1,6,0,8,0,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step119959 : Forces 14 118 13 [1,6,11,8,0,4,0,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step119960 : Forces 14 118 13 [1,6,11,8,12,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119961 : Forces 14 118 13 [1,6,11,8,0,4,12,9,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step153859 : Forces 14 118 14 [1,6,11,8,0,4,0,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153860 : Forces 14 118 14 [1,6,11,8,13,4,0,9,12,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153861 : Forces 14 118 14 [1,6,11,8,0,4,13,9,12,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step153862 : Forces 14 118 14 [1,6,11,8,0,4,0,9,12,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119962 : Forces 14 118 13 [1,6,11,8,0,4,0,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153860⟩, True.intro⟩, step153861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119963 : Forces 14 118 13 [1,6,11,8,0,4,0,9,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72844 : Forces 14 118 12 [1,6,11,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119960⟩, True.intro⟩, step119961⟩, True.intro⟩, step119962⟩, True.intro⟩, step119963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72845 : Forces 14 118 12 [1,6,0,8,11,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c834618830c2),(555,p 0x1b356a2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step119964 : Forces 14 118 13 [1,6,0,8,0,4,11,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step119965 : Forces 14 118 13 [1,6,12,8,0,4,11,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step119966 : Forces 14 118 13 [1,6,0,8,12,4,11,9,0,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step153863 : Forces 14 118 14 [1,6,0,8,0,4,11,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153864 : Forces 14 118 14 [1,6,13,8,0,4,11,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step153865 : Forces 14 118 14 [1,6,0,8,13,4,11,9,12,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153866 : Forces 14 118 14 [1,6,0,8,0,4,11,9,12,10,13,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step119967 : Forces 14 118 13 [1,6,0,8,0,4,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153864⟩, True.intro⟩, step153865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119968 : Forces 14 118 13 [1,6,0,8,0,4,11,9,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step72846 : Forces 14 118 12 [1,6,0,8,0,4,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119965⟩, True.intro⟩, step119966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119967⟩, True.intro⟩, step119968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119969 : Forces 14 118 13 [1,6,0,8,0,4,0,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step119970 : Forces 14 118 13 [1,6,12,8,0,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step119971 : Forces 14 118 13 [1,6,0,8,12,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step119972 : Forces 14 118 13 [1,6,0,8,0,4,12,9,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119973 : Forces 14 118 13 [1,6,0,8,0,4,0,9,11,10,12,3,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step72847 : Forces 14 118 12 [1,6,0,8,0,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119970⟩, True.intro⟩, step119971⟩, True.intro⟩, step119972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72848 : Forces 14 118 12 [1,6,0,8,0,4,0,9,0,10,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38434 : Forces 14 118 11 [1,6,0,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72844⟩, True.intro⟩, step72845⟩, True.intro⟩, step72846⟩, True.intro⟩, step72847⟩, True.intro⟩, step72848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72849 : Forces 14 118 12 [1,6,0,8,0,4,0,9,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step72850 : Forces 14 118 12 [1,6,11,8,0,4,0,9,0,0,10,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step72851 : Forces 14 118 12 [1,6,0,8,11,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step72852 : Forces 14 118 12 [1,6,0,8,0,4,11,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step119974 : Forces 14 118 13 [1,6,0,8,0,4,0,9,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step119975 : Forces 14 118 13 [1,6,12,8,0,4,0,9,11,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step119976 : Forces 14 118 13 [1,6,0,8,12,4,0,9,11,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step170207 : Forces 14 118 15 [1,6,0,8,0,4,12,9,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170208 : Forces 14 118 15 [1,6,14,8,0,4,12,9,11,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step186011 : Forces 14 118 18 [1,6,0,8,14,4,12,9,11,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186012 : Forces 14 118 18 [1,6,17,8,14,4,12,9,11,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step186013 : Forces 14 118 18 [1,6,0,8,14,4,12,9,11,17,10,3,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step184012 : Forces 14 118 17 [1,6,0,8,14,4,12,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step186011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178952 : Forces 14 118 16 [1,6,0,8,14,4,12,9,11,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step184012
  decide +kernel

theorem step170209 : Forces 14 118 15 [1,6,0,8,14,4,12,9,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178952
  decide +kernel

theorem step170210 : Forces 14 118 15 [1,6,0,8,0,4,12,9,11,14,10,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step153867 : Forces 14 118 14 [1,6,0,8,0,4,12,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170208⟩, True.intro⟩, step170209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119977 : Forces 14 118 13 [1,6,0,8,0,4,12,9,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153867
  decide +kernel

theorem step119978 : Forces 14 118 13 [1,6,0,8,0,4,0,9,11,12,10,3,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step72853 : Forces 14 118 12 [1,6,0,8,0,4,0,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step119974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119975⟩, True.intro⟩, step119976⟩, True.intro⟩, step119977⟩, True.intro⟩, True.intro⟩, step119978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72854 : Forces 14 118 12 [1,6,0,8,0,4,0,9,0,11,10,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38435 : Forces 14 118 11 [1,6,0,8,0,4,0,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step72849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72850⟩, True.intro⟩, step72851⟩, True.intro⟩, step72852⟩, True.intro⟩, step72853⟩, step72854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20709 : Forces 14 118 10 [1,6,0,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38430⟩, True.intro⟩, step38431⟩, True.intro⟩, step38432⟩, True.intro⟩, step38433⟩, step38434⟩, step38435⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

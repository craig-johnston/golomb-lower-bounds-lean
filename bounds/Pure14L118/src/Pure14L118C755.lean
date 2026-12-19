import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37471 : Forces 14 118 11 [1,6,0,4,0,8,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37472 : Forces 14 118 11 [1,6,10,4,0,8,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step37473 : Forces 14 118 11 [1,6,0,4,10,8,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step70438 : Forces 14 118 12 [1,6,0,4,0,8,9,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70439 : Forces 14 118 12 [1,6,11,4,0,8,9,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step70440 : Forces 14 118 12 [1,6,0,4,11,8,9,10,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116894 : Forces 14 118 13 [1,6,0,4,0,8,9,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step116895 : Forces 14 118 13 [1,6,12,4,0,8,9,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step116896 : Forces 14 118 13 [1,6,0,4,12,8,9,10,11,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0x36d9aa48b520528e34518828c2),(1,p 0x1b6cb524529034518828c2)] ?_
  decide +kernel

theorem step152023 : Forces 14 118 14 [1,6,0,4,0,8,9,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152024 : Forces 14 118 14 [1,6,13,4,0,8,9,10,11,12,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152025 : Forces 14 118 14 [1,6,0,4,13,8,9,10,11,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152026 : Forces 14 118 14 [1,6,0,4,0,8,9,10,11,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step116897 : Forces 14 118 13 [1,6,0,4,0,8,9,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152024⟩, True.intro⟩, step152025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116898 : Forces 14 118 13 [1,6,0,4,0,8,9,10,11,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70441 : Forces 14 118 12 [1,6,0,4,0,8,9,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step116894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116895⟩, True.intro⟩, step116896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116897⟩, step116898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116899 : Forces 14 118 13 [1,6,0,4,0,8,9,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116900 : Forces 14 118 13 [1,6,12,4,0,8,9,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step116901 : Forces 14 118 13 [1,6,0,4,12,8,9,10,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152027 : Forces 14 118 14 [1,6,0,4,0,8,9,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152028 : Forces 14 118 14 [1,6,13,4,0,8,9,10,12,11,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152029 : Forces 14 118 14 [1,6,0,4,13,8,9,10,12,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152030 : Forces 14 118 14 [1,6,0,4,0,8,9,10,12,11,13,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step116902 : Forces 14 118 13 [1,6,0,4,0,8,9,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152028⟩, True.intro⟩, step152029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116903 : Forces 14 118 13 [1,6,0,4,0,8,9,10,0,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70442 : Forces 14 118 12 [1,6,0,4,0,8,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step116899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116900⟩, True.intro⟩, step116901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116902⟩, True.intro⟩, step116903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116904 : Forces 14 118 13 [1,6,0,4,0,8,9,10,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116905 : Forces 14 118 13 [1,6,12,4,0,8,9,10,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step116906 : Forces 14 118 13 [1,6,0,4,12,8,9,10,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152031 : Forces 14 118 14 [1,6,0,4,0,8,9,10,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152032 : Forces 14 118 14 [1,6,13,4,0,8,9,10,12,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152033 : Forces 14 118 14 [1,6,0,4,13,8,9,10,12,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152034 : Forces 14 118 14 [1,6,0,4,0,8,9,10,12,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step116907 : Forces 14 118 13 [1,6,0,4,0,8,9,10,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152032⟩, True.intro⟩, step152033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116908 : Forces 14 118 13 [1,6,0,4,0,8,9,10,0,12,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step70443 : Forces 14 118 12 [1,6,0,4,0,8,9,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step116904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116905⟩, True.intro⟩, step116906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116907⟩, step116908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37474 : Forces 14 118 11 [1,6,0,4,0,8,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70439⟩, True.intro⟩, step70440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70441⟩, step70442⟩, step70443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70444 : Forces 14 118 12 [1,6,0,4,0,8,9,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70445 : Forces 14 118 12 [1,6,11,4,0,8,9,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step70446 : Forces 14 118 12 [1,6,0,4,11,8,9,0,10,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step116909 : Forces 14 118 13 [1,6,0,4,0,8,9,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step116910 : Forces 14 118 13 [1,6,12,4,0,8,9,11,10,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0x6d529491a3148)] ?_
  decide +kernel

theorem step116911 : Forces 14 118 13 [1,6,0,4,12,8,9,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step152035 : Forces 14 118 14 [1,6,0,4,0,8,9,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152036 : Forces 14 118 14 [1,6,13,4,0,8,9,11,10,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step152037 : Forces 14 118 14 [1,6,0,4,13,8,9,11,10,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152038 : Forces 14 118 14 [1,6,0,4,0,8,9,11,10,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step116912 : Forces 14 118 13 [1,6,0,4,0,8,9,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152036⟩, True.intro⟩, step152037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116913 : Forces 14 118 13 [1,6,0,4,0,8,9,11,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70447 : Forces 14 118 12 [1,6,0,4,0,8,9,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step116909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116910⟩, True.intro⟩, step116911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116912⟩, step116913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116914 : Forces 14 118 13 [1,6,0,4,0,8,9,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step116915 : Forces 14 118 13 [1,6,12,4,0,8,9,0,10,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454941c420c3c62902946)] ?_
  decide +kernel

theorem step116916 : Forces 14 118 13 [1,6,0,4,12,8,9,0,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step116917 : Forces 14 118 13 [1,6,0,4,0,8,9,12,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step116918 : Forces 14 118 13 [1,6,0,4,0,8,9,0,10,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70448 : Forces 14 118 12 [1,6,0,4,0,8,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step116914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116915⟩, True.intro⟩, step116916⟩, True.intro⟩, True.intro⟩, step116917⟩, True.intro⟩, True.intro⟩, step116918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116919 : Forces 14 118 13 [1,6,0,4,0,8,9,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step116920 : Forces 14 118 13 [1,6,12,4,0,8,9,0,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step116921 : Forces 14 118 13 [1,6,0,4,12,8,9,0,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152039 : Forces 14 118 14 [1,6,0,4,0,8,9,12,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152040 : Forces 14 118 14 [1,6,13,4,0,8,9,12,10,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step152041 : Forces 14 118 14 [1,6,0,4,13,8,9,12,10,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step152042 : Forces 14 118 14 [1,6,0,4,0,8,9,12,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step116922 : Forces 14 118 13 [1,6,0,4,0,8,9,12,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152040⟩, True.intro⟩, step152041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116923 : Forces 14 118 13 [1,6,0,4,0,8,9,0,10,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70449 : Forces 14 118 12 [1,6,0,4,0,8,9,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step116919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116920⟩, True.intro⟩, step116921⟩, True.intro⟩, True.intro⟩, step116922⟩, True.intro⟩, step116923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37475 : Forces 14 118 11 [1,6,0,4,0,8,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70445⟩, True.intro⟩, step70446⟩, True.intro⟩, True.intro⟩, step70447⟩, True.intro⟩, step70448⟩, step70449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70450 : Forces 14 118 12 [1,6,0,4,0,8,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70451 : Forces 14 118 12 [1,6,11,4,0,8,9,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step70452 : Forces 14 118 12 [1,6,0,4,11,8,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step116924 : Forces 14 118 13 [1,6,0,4,0,8,9,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116925 : Forces 14 118 13 [1,6,12,4,0,8,9,11,0,10,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0xd9ab51529281293911ca40c51852882942),(1389,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step116926 : Forces 14 118 13 [1,6,0,4,12,8,9,11,0,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step152043 : Forces 14 118 14 [1,6,0,4,0,8,9,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152044 : Forces 14 118 14 [1,6,13,4,0,8,9,11,12,10,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step152045 : Forces 14 118 14 [1,6,0,4,13,8,9,11,12,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152046 : Forces 14 118 14 [1,6,0,4,0,8,9,11,12,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step116927 : Forces 14 118 13 [1,6,0,4,0,8,9,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152044⟩, True.intro⟩, step152045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116928 : Forces 14 118 13 [1,6,0,4,0,8,9,11,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70453 : Forces 14 118 12 [1,6,0,4,0,8,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step116924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116925⟩, True.intro⟩, step116926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116927⟩, True.intro⟩, step116928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116929 : Forces 14 118 13 [1,6,0,4,0,8,9,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step116930 : Forces 14 118 13 [1,6,12,4,0,8,9,0,11,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454941c420c3c62902946)] ?_
  decide +kernel

theorem step116931 : Forces 14 118 13 [1,6,0,4,12,8,9,0,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step116932 : Forces 14 118 13 [1,6,0,4,0,8,9,12,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step116933 : Forces 14 118 13 [1,6,0,4,0,8,9,0,11,10,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70454 : Forces 14 118 12 [1,6,0,4,0,8,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step116929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116930⟩, True.intro⟩, step116931⟩, True.intro⟩, True.intro⟩, step116932⟩, True.intro⟩, True.intro⟩, step116933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70455 : Forces 14 118 12 [1,6,0,4,0,8,9,0,0,10,11,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37476 : Forces 14 118 11 [1,6,0,4,0,8,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70451⟩, True.intro⟩, step70452⟩, True.intro⟩, True.intro⟩, step70453⟩, step70454⟩, True.intro⟩, step70455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70456 : Forces 14 118 12 [1,6,0,4,0,8,9,0,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70457 : Forces 14 118 12 [1,6,11,4,0,8,9,0,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70458 : Forces 14 118 12 [1,6,0,4,11,8,9,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step116934 : Forces 14 118 13 [1,6,0,4,0,8,9,11,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116935 : Forces 14 118 13 [1,6,12,4,0,8,9,11,0,0,10,3,2] [] Required := by
  refine priced 10001 [(833,p 0xdae525025271e3148),(834,p 0xdaa4a5025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step116936 : Forces 14 118 13 [1,6,0,4,12,8,9,11,0,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step169370 : Forces 14 118 15 [1,6,0,4,0,8,9,11,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169371 : Forces 14 118 15 [1,6,14,4,0,8,9,11,12,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step183745 : Forces 14 118 17 [1,6,0,4,14,8,9,11,12,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183746 : Forces 14 118 17 [1,6,16,4,14,8,9,11,12,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step183747 : Forces 14 118 17 [1,6,0,4,14,8,9,11,12,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step178434 : Forces 14 118 16 [1,6,0,4,14,8,9,11,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step183745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169372 : Forces 14 118 15 [1,6,0,4,14,8,9,11,12,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178434
  decide +kernel

theorem step169373 : Forces 14 118 15 [1,6,0,4,0,8,9,11,12,14,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step152047 : Forces 14 118 14 [1,6,0,4,0,8,9,11,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169371⟩, True.intro⟩, step169372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116937 : Forces 14 118 13 [1,6,0,4,0,8,9,11,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152047
  decide +kernel

theorem step116938 : Forces 14 118 13 [1,6,0,4,0,8,9,11,0,12,10,3,2] [] Required := by
  refine priced 10002 [(833,p 0x2e525025271e314824418820c2),(834,p 0x2a4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step70459 : Forces 14 118 12 [1,6,0,4,0,8,9,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step116934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116935⟩, True.intro⟩, step116936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116937⟩, step116938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116939 : Forces 14 118 13 [1,6,0,4,0,8,9,0,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step116940 : Forces 14 118 13 [1,6,12,4,0,8,9,0,11,0,10,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495250712830f1ca40c51852882942),(1333,p 0x2a52924c841c314a),(667,p 0xa94a489420294a)] ?_
  decide +kernel

theorem step116941 : Forces 14 118 13 [1,6,0,4,12,8,9,0,11,0,10,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x3652924c941c420c2c418820c2),(2857,p 0xa5284210)] ?_
  decide +kernel

theorem step169374 : Forces 14 118 15 [1,6,0,4,0,8,9,12,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169375 : Forces 14 118 15 [1,6,14,4,0,8,9,12,11,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step183748 : Forces 14 118 17 [1,6,0,4,14,8,9,12,11,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183749 : Forces 14 118 17 [1,6,16,4,14,8,9,12,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step183750 : Forces 14 118 17 [1,6,0,4,14,8,9,12,11,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step178435 : Forces 14 118 16 [1,6,0,4,14,8,9,12,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step183748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169376 : Forces 14 118 15 [1,6,0,4,14,8,9,12,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178435
  decide +kernel

theorem step169377 : Forces 14 118 15 [1,6,0,4,0,8,9,12,11,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152048 : Forces 14 118 14 [1,6,0,4,0,8,9,12,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169375⟩, True.intro⟩, step169376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116942 : Forces 14 118 13 [1,6,0,4,0,8,9,12,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152048
  decide +kernel

theorem step116943 : Forces 14 118 13 [1,6,0,4,0,8,9,0,11,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step70460 : Forces 14 118 12 [1,6,0,4,0,8,9,0,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step116939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116940⟩, True.intro⟩, step116941⟩, True.intro⟩, True.intro⟩, step116942⟩, True.intro⟩, step116943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70461 : Forces 14 118 12 [1,6,0,4,0,8,9,0,0,11,10,3,2] [] Required := by
  refine priced 20 [(2,p 0xdaa4a0e21061e39482c418820c2),(1,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step37477 : Forces 14 118 11 [1,6,0,4,0,8,9,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70457⟩, True.intro⟩, step70458⟩, True.intro⟩, True.intro⟩, step70459⟩, step70460⟩, step70461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20252 : Forces 14 118 10 [1,6,0,4,0,8,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37472⟩, True.intro⟩, step37473⟩, True.intro⟩, True.intro⟩, step37474⟩, step37475⟩, step37476⟩, step37477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37478 : Forces 14 118 11 [1,6,0,4,0,8,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step37479 : Forces 14 118 11 [1,6,10,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6d729282641cc3462902946),(1034,p 0x1b5d529282641cc3462902946),(345,p 0x1b5d529282239cc3462902946),(690,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step37480 : Forces 14 118 11 [1,6,0,4,10,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step70462 : Forces 14 118 12 [1,6,0,4,0,8,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step70463 : Forces 14 118 12 [1,6,11,4,0,8,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step70464 : Forces 14 118 12 [1,6,0,4,11,8,10,9,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116944 : Forces 14 118 13 [1,6,0,4,0,8,10,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step116945 : Forces 14 118 13 [1,6,12,4,0,8,10,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step116946 : Forces 14 118 13 [1,6,0,4,12,8,10,9,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step152049 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152050 : Forces 14 118 14 [1,6,13,4,0,8,10,9,11,12,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152051 : Forces 14 118 14 [1,6,0,4,13,8,10,9,11,12,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step152052 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,12,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step116947 : Forces 14 118 13 [1,6,0,4,0,8,10,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152050⟩, True.intro⟩, step152051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152053 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152054 : Forces 14 118 14 [1,6,13,4,0,8,10,9,11,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152055 : Forces 14 118 14 [1,6,0,4,13,8,10,9,11,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152056 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step116948 : Forces 14 118 13 [1,6,0,4,0,8,10,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step152053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152054⟩, True.intro⟩, step152055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70465 : Forces 14 118 12 [1,6,0,4,0,8,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step116944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116945⟩, True.intro⟩, step116946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116947⟩, step116948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116949 : Forces 14 118 13 [1,6,0,4,0,8,10,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116950 : Forces 14 118 13 [1,6,12,4,0,8,10,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step116951 : Forces 14 118 13 [1,6,0,4,12,8,10,9,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step152057 : Forces 14 118 14 [1,6,0,4,0,8,10,9,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152058 : Forces 14 118 14 [1,6,13,4,0,8,10,9,12,11,0,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step152059 : Forces 14 118 14 [1,6,0,4,13,8,10,9,12,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152060 : Forces 14 118 14 [1,6,0,4,0,8,10,9,12,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step116952 : Forces 14 118 13 [1,6,0,4,0,8,10,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152058⟩, True.intro⟩, step152059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152061 : Forces 14 118 14 [1,6,0,4,0,8,10,9,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152062 : Forces 14 118 14 [1,6,13,4,0,8,10,9,0,11,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152063 : Forces 14 118 14 [1,6,0,4,13,8,10,9,0,11,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152064 : Forces 14 118 14 [1,6,0,4,0,8,10,9,13,11,12,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step116953 : Forces 14 118 13 [1,6,0,4,0,8,10,9,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step152061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152062⟩, True.intro⟩, step152063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70466 : Forces 14 118 12 [1,6,0,4,0,8,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step116949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116950⟩, True.intro⟩, step116951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116952⟩, True.intro⟩, step116953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116954 : Forces 14 118 13 [1,6,0,4,0,8,10,9,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116955 : Forces 14 118 13 [1,6,12,4,0,8,10,9,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step116956 : Forces 14 118 13 [1,6,0,4,12,8,10,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152065 : Forces 14 118 14 [1,6,0,4,0,8,10,9,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152066 : Forces 14 118 14 [1,6,13,4,0,8,10,9,12,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step152067 : Forces 14 118 14 [1,6,0,4,13,8,10,9,12,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152068 : Forces 14 118 14 [1,6,0,4,0,8,10,9,12,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step116957 : Forces 14 118 13 [1,6,0,4,0,8,10,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152066⟩, True.intro⟩, step152067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152069 : Forces 14 118 14 [1,6,0,4,0,8,10,9,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152070 : Forces 14 118 14 [1,6,13,4,0,8,10,9,0,12,11,3,2] [] Required := by
  refine collision 1 4 9 11 23 ?_
  decide +kernel

theorem step178436 : Forces 14 118 16 [1,6,0,4,13,8,10,9,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step178437 : Forces 14 118 16 [1,6,15,4,13,8,10,9,0,12,11,3,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step178438 : Forces 14 118 16 [1,6,0,4,13,8,10,9,15,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step169378 : Forces 14 118 15 [1,6,0,4,13,8,10,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step178436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152071 : Forces 14 118 14 [1,6,0,4,13,8,10,9,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169378
  decide +kernel

theorem step178439 : Forces 14 118 16 [1,6,0,4,0,8,10,9,13,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step178440 : Forces 14 118 16 [1,6,15,4,0,8,10,9,13,12,11,3,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step178441 : Forces 14 118 16 [1,6,0,4,15,8,10,9,13,12,11,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step169379 : Forces 14 118 15 [1,6,0,4,0,8,10,9,13,12,11,3,2] [] Required := by
  refine splitGap ?_ step178439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178440⟩, True.intro⟩, step178441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152072 : Forces 14 118 14 [1,6,0,4,0,8,10,9,13,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169379
  decide +kernel

theorem step116958 : Forces 14 118 13 [1,6,0,4,0,8,10,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step152069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152070⟩, True.intro⟩, step152071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70467 : Forces 14 118 12 [1,6,0,4,0,8,10,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step116954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116955⟩, True.intro⟩, step116956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116957⟩, step116958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37481 : Forces 14 118 11 [1,6,0,4,0,8,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70463⟩, True.intro⟩, step70464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70465⟩, step70466⟩, step70467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70468 : Forces 14 118 12 [1,6,0,4,0,8,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step70469 : Forces 14 118 12 [1,6,11,4,0,8,0,9,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step70470 : Forces 14 118 12 [1,6,0,4,11,8,0,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step70471 : Forces 14 118 12 [1,6,0,4,0,8,11,9,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step116959 : Forces 14 118 13 [1,6,0,4,0,8,0,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step116960 : Forces 14 118 13 [1,6,12,4,0,8,0,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step116961 : Forces 14 118 13 [1,6,0,4,12,8,0,9,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step116962 : Forces 14 118 13 [1,6,0,4,0,8,12,9,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step116963 : Forces 14 118 13 [1,6,0,4,0,8,0,9,10,11,12,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step70472 : Forces 14 118 12 [1,6,0,4,0,8,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step116959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116960⟩, True.intro⟩, step116961⟩, True.intro⟩, step116962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116964 : Forces 14 118 13 [1,6,0,4,0,8,0,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step116965 : Forces 14 118 13 [1,6,12,4,0,8,0,9,10,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step116966 : Forces 14 118 13 [1,6,0,4,12,8,0,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152073 : Forces 14 118 14 [1,6,0,4,0,8,12,9,10,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152074 : Forces 14 118 14 [1,6,13,4,0,8,12,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152075 : Forces 14 118 14 [1,6,0,4,13,8,12,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step152076 : Forces 14 118 14 [1,6,0,4,0,8,12,9,10,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step116967 : Forces 14 118 13 [1,6,0,4,0,8,12,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step152073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152074⟩, True.intro⟩, step152075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116968 : Forces 14 118 13 [1,6,0,4,0,8,0,9,10,12,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step70473 : Forces 14 118 12 [1,6,0,4,0,8,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step116964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116965⟩, True.intro⟩, step116966⟩, True.intro⟩, step116967⟩, True.intro⟩, True.intro⟩, step116968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37482 : Forces 14 118 11 [1,6,0,4,0,8,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70469⟩, True.intro⟩, step70470⟩, True.intro⟩, step70471⟩, True.intro⟩, True.intro⟩, step70472⟩, step70473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70474 : Forces 14 118 12 [1,6,0,4,0,8,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70475 : Forces 14 118 12 [1,6,11,4,0,8,0,9,0,10,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xd9ab51529282241cc3462902946),(667,p 0x1ab59525282241cc3462902946)] ?_
  decide +kernel

theorem step70476 : Forces 14 118 12 [1,6,0,4,11,8,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step116969 : Forces 14 118 13 [1,6,0,4,0,8,11,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116970 : Forces 14 118 13 [1,6,12,4,0,8,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step116971 : Forces 14 118 13 [1,6,0,4,12,8,11,9,0,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step152077 : Forces 14 118 14 [1,6,0,4,0,8,11,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152078 : Forces 14 118 14 [1,6,13,4,0,8,11,9,12,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step152079 : Forces 14 118 14 [1,6,0,4,13,8,11,9,12,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step152080 : Forces 14 118 14 [1,6,0,4,0,8,11,9,12,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step116972 : Forces 14 118 13 [1,6,0,4,0,8,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152078⟩, True.intro⟩, step152079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152081 : Forces 14 118 14 [1,6,0,4,0,8,11,9,0,10,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152082 : Forces 14 118 14 [1,6,13,4,0,8,11,9,0,10,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152083 : Forces 14 118 14 [1,6,0,4,13,8,11,9,0,10,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152084 : Forces 14 118 14 [1,6,0,4,0,8,11,9,13,10,12,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step116973 : Forces 14 118 13 [1,6,0,4,0,8,11,9,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step152081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152082⟩, True.intro⟩, step152083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70477 : Forces 14 118 12 [1,6,0,4,0,8,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step116969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116970⟩, True.intro⟩, step116971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116972⟩, True.intro⟩, step116973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116974 : Forces 14 118 13 [1,6,0,4,0,8,0,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step116975 : Forces 14 118 13 [1,6,12,4,0,8,0,9,11,10,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a4a9273111ca40c51862883142),(4,p 0x1b356a2641cc3462902946)] ?_
  decide +kernel

theorem step116976 : Forces 14 118 13 [1,6,0,4,12,8,0,9,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step116977 : Forces 14 118 13 [1,6,0,4,0,8,12,9,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step116978 : Forces 14 118 13 [1,6,0,4,0,8,0,9,11,10,12,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70478 : Forces 14 118 12 [1,6,0,4,0,8,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step116974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116975⟩, True.intro⟩, step116976⟩, True.intro⟩, step116977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116979 : Forces 14 118 13 [1,6,0,4,0,8,0,9,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step116980 : Forces 14 118 13 [1,6,12,4,0,8,0,9,0,10,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step116981 : Forces 14 118 13 [1,6,0,4,12,8,0,9,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step116982 : Forces 14 118 13 [1,6,0,4,0,8,12,9,0,10,11,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step116983 : Forces 14 118 13 [1,6,0,4,0,8,0,9,12,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step70479 : Forces 14 118 12 [1,6,0,4,0,8,0,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step116979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116980⟩, True.intro⟩, step116981⟩, True.intro⟩, step116982⟩, True.intro⟩, step116983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37483 : Forces 14 118 11 [1,6,0,4,0,8,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70475⟩, True.intro⟩, step70476⟩, True.intro⟩, step70477⟩, True.intro⟩, step70478⟩, True.intro⟩, step70479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70480 : Forces 14 118 12 [1,6,0,4,0,8,0,9,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70481 : Forces 14 118 12 [1,6,11,4,0,8,0,9,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step70482 : Forces 14 118 12 [1,6,0,4,11,8,0,9,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step116984 : Forces 14 118 13 [1,6,0,4,0,8,11,9,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116985 : Forces 14 118 13 [1,6,12,4,0,8,11,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step116986 : Forces 14 118 13 [1,6,0,4,12,8,11,9,0,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step169380 : Forces 14 118 15 [1,6,0,4,0,8,11,9,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169381 : Forces 14 118 15 [1,6,14,4,0,8,11,9,12,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step183751 : Forces 14 118 17 [1,6,0,4,14,8,11,9,12,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183752 : Forces 14 118 17 [1,6,16,4,14,8,11,9,12,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step183753 : Forces 14 118 17 [1,6,0,4,14,8,11,9,12,16,10,3,2] [] Required := by
  refine collision 3 6 9 11 26 ?_
  decide +kernel

theorem step178442 : Forces 14 118 16 [1,6,0,4,14,8,11,9,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step183751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169382 : Forces 14 118 15 [1,6,0,4,14,8,11,9,12,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178442
  decide +kernel

theorem step183754 : Forces 14 118 17 [1,6,0,4,0,8,11,9,12,14,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step183755 : Forces 14 118 17 [1,6,16,4,0,8,11,9,12,14,10,3,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step183756 : Forces 14 118 17 [1,6,0,4,16,8,11,9,12,14,10,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step178443 : Forces 14 118 16 [1,6,0,4,0,8,11,9,12,14,10,3,2] [] Required := by
  refine splitGap ?_ step183754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183755⟩, True.intro⟩, step183756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169383 : Forces 14 118 15 [1,6,0,4,0,8,11,9,12,14,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178443
  decide +kernel

theorem step152085 : Forces 14 118 14 [1,6,0,4,0,8,11,9,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169381⟩, True.intro⟩, step169382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116987 : Forces 14 118 13 [1,6,0,4,0,8,11,9,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152085
  decide +kernel

theorem step169384 : Forces 14 118 15 [1,6,0,4,0,8,11,9,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step169385 : Forces 14 118 15 [1,6,14,4,0,8,11,9,0,12,10,3,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step169386 : Forces 14 118 15 [1,6,0,4,14,8,11,9,0,12,10,3,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step169387 : Forces 14 118 15 [1,6,0,4,0,8,11,9,14,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step152086 : Forces 14 118 14 [1,6,0,4,0,8,11,9,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step169384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169385⟩, True.intro⟩, step169386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116988 : Forces 14 118 13 [1,6,0,4,0,8,11,9,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152086
  decide +kernel

theorem step70483 : Forces 14 118 12 [1,6,0,4,0,8,11,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step116984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116985⟩, True.intro⟩, step116986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116987⟩, step116988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116989 : Forces 14 118 13 [1,6,0,4,0,8,0,9,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step116990 : Forces 14 118 13 [1,6,12,4,0,8,0,9,11,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x365a9229482641cc3462902946),(1,p 0x16a5111ce61a2948),(1,p 0x14a50839c314a)] ?_
  decide +kernel

theorem step116991 : Forces 14 118 13 [1,6,0,4,12,8,0,9,11,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step116992 : Forces 14 118 13 [1,6,0,4,0,8,12,9,11,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step116993 : Forces 14 118 13 [1,6,0,4,0,8,0,9,11,12,10,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step70484 : Forces 14 118 12 [1,6,0,4,0,8,0,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step116989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116990⟩, True.intro⟩, step116991⟩, True.intro⟩, step116992⟩, True.intro⟩, True.intro⟩, step116993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70485 : Forces 14 118 12 [1,6,0,4,0,8,0,9,0,11,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd94941320e61e39482c418820c2),(769,p 0xa92941120e61a314824418820c2),(1539,p 0x12948739c294a)] ?_
  decide +kernel

theorem step37484 : Forces 14 118 11 [1,6,0,4,0,8,0,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step70480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70481⟩, True.intro⟩, step70482⟩, True.intro⟩, step70483⟩, True.intro⟩, step70484⟩, step70485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20253 : Forces 14 118 10 [1,6,0,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37479⟩, True.intro⟩, step37480⟩, True.intro⟩, step37481⟩, True.intro⟩, step37482⟩, step37483⟩, step37484⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40511 : Forces 14 118 11 [1,7,0,6,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step40512 : Forces 14 118 11 [1,7,10,6,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6db35492aa92730f18a40c51852882942),(333,p 0xdaa52925531ce61a2948),(1000,p 0xdaa52924d11ce61a2948),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step40513 : Forces 14 118 11 [1,7,0,6,10,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step77809 : Forces 14 118 12 [1,7,0,6,0,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77810 : Forces 14 118 12 [1,7,11,6,0,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step77811 : Forces 14 118 12 [1,7,0,6,11,9,10,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step125831 : Forces 14 118 13 [1,7,0,6,0,9,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125832 : Forces 14 118 13 [1,7,12,6,0,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step125833 : Forces 14 118 13 [1,7,0,6,12,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125834 : Forces 14 118 13 [1,7,0,6,0,9,10,11,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125835 : Forces 14 118 13 [1,7,0,6,0,9,10,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77812 : Forces 14 118 12 [1,7,0,6,0,9,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125832⟩, True.intro⟩, step125833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125834⟩, step125835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77813 : Forces 14 118 12 [1,7,0,6,0,9,10,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125836 : Forces 14 118 13 [1,7,0,6,0,9,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125837 : Forces 14 118 13 [1,7,12,6,0,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157292 : Forces 14 118 14 [1,7,0,6,12,9,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157293 : Forces 14 118 14 [1,7,13,6,12,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step157294 : Forces 14 118 14 [1,7,0,6,12,9,10,13,4,0,11,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step157295 : Forces 14 118 14 [1,7,0,6,12,9,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step125838 : Forces 14 118 13 [1,7,0,6,12,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157294⟩, True.intro⟩, step157295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125839 : Forces 14 118 13 [1,7,0,6,0,9,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125840 : Forces 14 118 13 [1,7,0,6,0,9,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77814 : Forces 14 118 12 [1,7,0,6,0,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125837⟩, True.intro⟩, step125838⟩, True.intro⟩, True.intro⟩, step125839⟩, True.intro⟩, step125840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40514 : Forces 14 118 11 [1,7,0,6,0,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77810⟩, True.intro⟩, step77811⟩, True.intro⟩, True.intro⟩, step77812⟩, True.intro⟩, step77813⟩, step77814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77815 : Forces 14 118 12 [1,7,0,6,0,9,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step77816 : Forces 14 118 12 [1,7,11,6,0,9,0,10,4,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48d520a9273111ca40c51862883142),(1,p 0x36d9aa48b520a92730f18a40c51852882942),(4,p 0x6d5294914a4131ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step77817 : Forces 14 118 12 [1,7,0,6,11,9,0,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step125841 : Forces 14 118 13 [1,7,0,6,0,9,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125842 : Forces 14 118 13 [1,7,12,6,0,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step125843 : Forces 14 118 13 [1,7,0,6,12,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125844 : Forces 14 118 13 [1,7,0,6,0,9,11,10,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step157296 : Forces 14 118 14 [1,7,0,6,0,9,11,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step157297 : Forces 14 118 14 [1,7,13,6,0,9,11,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157298 : Forces 14 118 14 [1,7,0,6,13,9,11,10,4,0,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step157299 : Forces 14 118 14 [1,7,0,6,0,9,11,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125845 : Forces 14 118 13 [1,7,0,6,0,9,11,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157297⟩, True.intro⟩, step157298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77818 : Forces 14 118 12 [1,7,0,6,0,9,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125842⟩, True.intro⟩, step125843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125844⟩, step125845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77819 : Forces 14 118 12 [1,7,0,6,0,9,0,10,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step77820 : Forces 14 118 12 [1,7,0,6,0,9,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40515 : Forces 14 118 11 [1,7,0,6,0,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77816⟩, True.intro⟩, step77817⟩, True.intro⟩, step77818⟩, True.intro⟩, True.intro⟩, step77819⟩, step77820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40516 : Forces 14 118 11 [1,7,0,6,0,9,0,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step77821 : Forces 14 118 12 [1,7,0,6,0,9,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77822 : Forces 14 118 12 [1,7,11,6,0,9,0,0,4,0,10,3,2] [] Required := by
  refine priced 10001 [(270,p 0x1b35492a992730f1ca40c51852882942),(541,p 0x6cd524aa649cc3c62902946),(1351,p 0x2a52924d11ce61a2948)] ?_
  decide +kernel

theorem step77823 : Forces 14 118 12 [1,7,0,6,11,9,0,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(312,p 0x1b354932a92730939441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492a992730839439c834518828c2),(312,p 0x2239ce)] ?_
  decide +kernel

theorem step125846 : Forces 14 118 13 [1,7,0,6,0,9,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125847 : Forces 14 118 13 [1,7,12,6,0,9,11,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step125848 : Forces 14 118 13 [1,7,0,6,12,9,11,0,4,0,10,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd524a928389418420a34518828c2),(370,p 0x366a9254941c4a0c2c418820c2),(1482,p 0x4210)] ?_
  decide +kernel

theorem step172154 : Forces 14 118 15 [1,7,0,6,0,9,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172155 : Forces 14 118 15 [1,7,14,6,0,9,11,12,4,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step172156 : Forces 14 118 15 [1,7,0,6,14,9,11,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step172157 : Forces 14 118 15 [1,7,0,6,0,9,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step157300 : Forces 14 118 14 [1,7,0,6,0,9,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172155⟩, True.intro⟩, step172156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125849 : Forces 14 118 13 [1,7,0,6,0,9,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157300
  decide +kernel

theorem step125850 : Forces 14 118 13 [1,7,0,6,0,9,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77824 : Forces 14 118 12 [1,7,0,6,0,9,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125847⟩, True.intro⟩, step125848⟩, True.intro⟩, True.intro⟩, step125849⟩, True.intro⟩, step125850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77825 : Forces 14 118 12 [1,7,0,6,0,9,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77826 : Forces 14 118 12 [1,7,0,6,0,9,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40517 : Forces 14 118 11 [1,7,0,6,0,9,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77822⟩, True.intro⟩, step77823⟩, True.intro⟩, step77824⟩, step77825⟩, True.intro⟩, step77826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21693 : Forces 14 118 10 [1,7,0,6,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40512⟩, True.intro⟩, step40513⟩, True.intro⟩, step40514⟩, step40515⟩, True.intro⟩, step40516⟩, step40517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40518 : Forces 14 118 11 [1,7,0,6,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40519 : Forces 14 118 11 [1,7,10,6,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77827 : Forces 14 118 12 [1,7,0,6,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77828 : Forces 14 118 12 [1,7,11,6,10,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step77829 : Forces 14 118 12 [1,7,0,6,10,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step125851 : Forces 14 118 13 [1,7,0,6,10,0,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125852 : Forces 14 118 13 [1,7,12,6,10,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step125853 : Forces 14 118 13 [1,7,0,6,10,12,9,11,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step125854 : Forces 14 118 13 [1,7,0,6,10,0,9,11,4,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125855 : Forces 14 118 13 [1,7,0,6,10,0,9,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77830 : Forces 14 118 12 [1,7,0,6,10,0,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125852⟩, True.intro⟩, True.intro⟩, step125853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125854⟩, step125855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77831 : Forces 14 118 12 [1,7,0,6,10,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step77832 : Forces 14 118 12 [1,7,0,6,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step40520 : Forces 14 118 11 [1,7,0,6,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77828⟩, True.intro⟩, True.intro⟩, step77829⟩, True.intro⟩, step77830⟩, True.intro⟩, step77831⟩, step77832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77833 : Forces 14 118 12 [1,7,0,6,0,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77834 : Forces 14 118 12 [1,7,11,6,0,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step77835 : Forces 14 118 12 [1,7,0,6,11,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step125856 : Forces 14 118 13 [1,7,0,6,0,10,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125857 : Forces 14 118 13 [1,7,12,6,0,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step125858 : Forces 14 118 13 [1,7,0,6,12,10,9,11,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step125859 : Forces 14 118 13 [1,7,0,6,0,10,9,11,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125860 : Forces 14 118 13 [1,7,0,6,0,10,9,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77836 : Forces 14 118 12 [1,7,0,6,0,10,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125857⟩, True.intro⟩, step125858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125859⟩, step125860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77837 : Forces 14 118 12 [1,7,0,6,0,10,9,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125861 : Forces 14 118 13 [1,7,0,6,0,10,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125862 : Forces 14 118 13 [1,7,12,6,0,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157301 : Forces 14 118 14 [1,7,0,6,12,10,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step157302 : Forces 14 118 14 [1,7,13,6,12,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step157303 : Forces 14 118 14 [1,7,0,6,12,10,9,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step157304 : Forces 14 118 14 [1,7,0,6,12,10,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step125863 : Forces 14 118 13 [1,7,0,6,12,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step157301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157303⟩, True.intro⟩, step157304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125864 : Forces 14 118 13 [1,7,0,6,0,10,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125865 : Forces 14 118 13 [1,7,0,6,0,10,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77838 : Forces 14 118 12 [1,7,0,6,0,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125862⟩, True.intro⟩, step125863⟩, True.intro⟩, True.intro⟩, step125864⟩, True.intro⟩, step125865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40521 : Forces 14 118 11 [1,7,0,6,0,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77834⟩, True.intro⟩, step77835⟩, True.intro⟩, True.intro⟩, step77836⟩, True.intro⟩, step77837⟩, step77838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77839 : Forces 14 118 12 [1,7,0,6,0,0,9,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77840 : Forces 14 118 12 [1,7,11,6,0,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step125866 : Forces 14 118 13 [1,7,0,6,11,0,9,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125867 : Forces 14 118 13 [1,7,12,6,11,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step125868 : Forces 14 118 13 [1,7,0,6,11,12,9,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step125869 : Forces 14 118 13 [1,7,0,6,11,0,9,10,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125870 : Forces 14 118 13 [1,7,0,6,11,0,9,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77841 : Forces 14 118 12 [1,7,0,6,11,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125867⟩, True.intro⟩, True.intro⟩, step125868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125869⟩, step125870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125871 : Forces 14 118 13 [1,7,0,6,0,11,9,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125872 : Forces 14 118 13 [1,7,12,6,0,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step125873 : Forces 14 118 13 [1,7,0,6,12,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step125874 : Forces 14 118 13 [1,7,0,6,0,11,9,10,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step157305 : Forces 14 118 14 [1,7,0,6,0,11,9,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step157306 : Forces 14 118 14 [1,7,13,6,0,11,9,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step157307 : Forces 14 118 14 [1,7,0,6,13,11,9,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step157308 : Forces 14 118 14 [1,7,0,6,0,11,9,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125875 : Forces 14 118 13 [1,7,0,6,0,11,9,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157306⟩, True.intro⟩, step157307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77842 : Forces 14 118 12 [1,7,0,6,0,11,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125872⟩, True.intro⟩, step125873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125874⟩, step125875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77843 : Forces 14 118 12 [1,7,0,6,0,0,9,10,4,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab48b5a0aa239482c518828c2),(1,p 0xd5ac79a294824418820c2)] ?_
  decide +kernel

theorem step77844 : Forces 14 118 12 [1,7,0,6,0,0,9,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40522 : Forces 14 118 11 [1,7,0,6,0,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77840⟩, True.intro⟩, step77841⟩, step77842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77843⟩, step77844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40523 : Forces 14 118 11 [1,7,0,6,0,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step77845 : Forces 14 118 12 [1,7,0,6,0,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step77846 : Forces 14 118 12 [1,7,11,6,0,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step77847 : Forces 14 118 12 [1,7,0,6,11,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b35492e520e4c831439882c518828c2),(790,p 0x1b35492a4a0e4c731439882c518828c2),(526,p 0x12840631818c6),(789,p 0x8420318c)] ?_
  decide +kernel

theorem step125876 : Forces 14 118 13 [1,7,0,6,0,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125877 : Forces 14 118 13 [1,7,12,6,0,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step125878 : Forces 14 118 13 [1,7,0,6,12,11,9,0,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step172158 : Forces 14 118 15 [1,7,0,6,0,11,9,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172159 : Forces 14 118 15 [1,7,14,6,0,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step172160 : Forces 14 118 15 [1,7,0,6,14,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step172161 : Forces 14 118 15 [1,7,0,6,0,11,9,12,4,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step157309 : Forces 14 118 14 [1,7,0,6,0,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172159⟩, True.intro⟩, step172160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125879 : Forces 14 118 13 [1,7,0,6,0,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157309
  decide +kernel

theorem step125880 : Forces 14 118 13 [1,7,0,6,0,11,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77848 : Forces 14 118 12 [1,7,0,6,0,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125877⟩, True.intro⟩, step125878⟩, True.intro⟩, True.intro⟩, step125879⟩, True.intro⟩, step125880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77849 : Forces 14 118 12 [1,7,0,6,0,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77850 : Forces 14 118 12 [1,7,0,6,0,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40524 : Forces 14 118 11 [1,7,0,6,0,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77846⟩, True.intro⟩, step77847⟩, step77848⟩, True.intro⟩, step77849⟩, True.intro⟩, step77850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21694 : Forces 14 118 10 [1,7,0,6,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40519⟩, True.intro⟩, step40520⟩, step40521⟩, True.intro⟩, step40522⟩, True.intro⟩, step40523⟩, step40524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40525 : Forces 14 118 11 [1,7,0,6,0,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step40526 : Forces 14 118 11 [1,7,10,6,0,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(270,p 0x6db35491aa4154d11ca40c51862883142),(271,p 0x6db354916a4134cf18a40c51852882942),(1081,p 0xdaa529229482679a2948),(270,p 0x6d529492679a2948)] ?_
  decide +kernel

theorem step77851 : Forces 14 118 12 [1,7,0,6,10,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77852 : Forces 14 118 12 [1,7,11,6,10,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step77853 : Forces 14 118 12 [1,7,0,6,10,11,0,9,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step125881 : Forces 14 118 13 [1,7,0,6,10,0,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125882 : Forces 14 118 13 [1,7,12,6,10,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step125883 : Forces 14 118 13 [1,7,0,6,10,12,11,9,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step125884 : Forces 14 118 13 [1,7,0,6,10,0,11,9,4,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step125885 : Forces 14 118 13 [1,7,0,6,10,0,11,9,4,0,12,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48c520528e4c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step77854 : Forces 14 118 12 [1,7,0,6,10,0,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125882⟩, True.intro⟩, True.intro⟩, step125883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125884⟩, step125885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77855 : Forces 14 118 12 [1,7,0,6,10,0,0,9,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77856 : Forces 14 118 12 [1,7,0,6,10,0,0,9,4,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step40527 : Forces 14 118 11 [1,7,0,6,10,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77852⟩, True.intro⟩, True.intro⟩, step77853⟩, step77854⟩, True.intro⟩, True.intro⟩, step77855⟩, step77856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77857 : Forces 14 118 12 [1,7,0,6,0,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step77858 : Forces 14 118 12 [1,7,11,6,0,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48d520a9273111ca40c51862883142),(1,p 0x36d9aa48b520a92730f18a40c51852882942),(4,p 0x6d5294914a4131ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step77859 : Forces 14 118 12 [1,7,0,6,11,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step125886 : Forces 14 118 13 [1,7,0,6,0,10,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125887 : Forces 14 118 13 [1,7,12,6,0,10,11,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step125888 : Forces 14 118 13 [1,7,0,6,12,10,11,9,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step125889 : Forces 14 118 13 [1,7,0,6,0,10,11,9,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step172162 : Forces 14 118 15 [1,7,0,6,0,10,11,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172163 : Forces 14 118 15 [1,7,14,6,0,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step172164 : Forces 14 118 15 [1,7,0,6,14,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step172165 : Forces 14 118 15 [1,7,0,6,0,10,11,9,4,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step157310 : Forces 14 118 14 [1,7,0,6,0,10,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172163⟩, True.intro⟩, step172164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125890 : Forces 14 118 13 [1,7,0,6,0,10,11,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step157310
  decide +kernel

theorem step77860 : Forces 14 118 12 [1,7,0,6,0,10,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125887⟩, True.intro⟩, step125888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125889⟩, step125890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77861 : Forces 14 118 12 [1,7,0,6,0,10,0,9,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step125891 : Forces 14 118 13 [1,7,0,6,0,10,0,9,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125892 : Forces 14 118 13 [1,7,12,6,0,10,0,9,4,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step125893 : Forces 14 118 13 [1,7,0,6,12,10,0,9,4,0,11,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step180100 : Forces 14 118 16 [1,7,0,6,0,10,12,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step180101 : Forces 14 118 16 [1,7,15,6,0,10,12,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step180102 : Forces 14 118 16 [1,7,0,6,15,10,12,9,4,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step180103 : Forces 14 118 16 [1,7,0,6,0,10,12,9,4,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172166 : Forces 14 118 15 [1,7,0,6,0,10,12,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180101⟩, True.intro⟩, step180102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157311 : Forces 14 118 14 [1,7,0,6,0,10,12,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172166
  decide +kernel

theorem step125894 : Forces 14 118 13 [1,7,0,6,0,10,12,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step157311
  decide +kernel

theorem step125895 : Forces 14 118 13 [1,7,0,6,0,10,0,9,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77862 : Forces 14 118 12 [1,7,0,6,0,10,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125892⟩, True.intro⟩, step125893⟩, True.intro⟩, step125894⟩, True.intro⟩, True.intro⟩, step125895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40528 : Forces 14 118 11 [1,7,0,6,0,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77858⟩, True.intro⟩, step77859⟩, True.intro⟩, step77860⟩, True.intro⟩, True.intro⟩, step77861⟩, step77862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77863 : Forces 14 118 12 [1,7,0,6,0,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77864 : Forces 14 118 12 [1,7,11,6,0,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step125896 : Forces 14 118 13 [1,7,0,6,11,0,10,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125897 : Forces 14 118 13 [1,7,12,6,11,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step125898 : Forces 14 118 13 [1,7,0,6,11,12,10,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step125899 : Forces 14 118 13 [1,7,0,6,11,0,10,9,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125900 : Forces 14 118 13 [1,7,0,6,11,0,10,9,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77865 : Forces 14 118 12 [1,7,0,6,11,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125897⟩, True.intro⟩, True.intro⟩, step125898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125899⟩, step125900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125901 : Forces 14 118 13 [1,7,0,6,0,11,10,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125902 : Forces 14 118 13 [1,7,12,6,0,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step125903 : Forces 14 118 13 [1,7,0,6,12,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step125904 : Forces 14 118 13 [1,7,0,6,0,11,10,9,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step172167 : Forces 14 118 15 [1,7,0,6,0,11,10,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172168 : Forces 14 118 15 [1,7,14,6,0,11,10,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step184494 : Forces 14 118 17 [1,7,0,6,14,11,10,9,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184495 : Forces 14 118 17 [1,7,16,6,14,11,10,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 6 9 23 ?_
  decide +kernel

theorem step184496 : Forces 14 118 17 [1,7,0,6,14,11,10,9,4,16,12,3,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step180104 : Forces 14 118 16 [1,7,0,6,14,11,10,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172169 : Forces 14 118 15 [1,7,0,6,14,11,10,9,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step180104
  decide +kernel

theorem step172170 : Forces 14 118 15 [1,7,0,6,0,11,10,9,4,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step157312 : Forces 14 118 14 [1,7,0,6,0,11,10,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172168⟩, True.intro⟩, step172169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125905 : Forces 14 118 13 [1,7,0,6,0,11,10,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step157312
  decide +kernel

theorem step77866 : Forces 14 118 12 [1,7,0,6,0,11,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125902⟩, True.intro⟩, step125903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125904⟩, step125905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77867 : Forces 14 118 12 [1,7,0,6,0,0,10,9,4,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab48b5a0aa239482c518828c2),(1,p 0xd5ac79a294824418820c2)] ?_
  decide +kernel

theorem step125906 : Forces 14 118 13 [1,7,0,6,0,0,10,9,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step125907 : Forces 14 118 13 [1,7,12,6,0,0,10,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step125908 : Forces 14 118 13 [1,7,0,6,12,0,10,9,4,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48c520528e4c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step180105 : Forces 14 118 16 [1,7,0,6,0,12,10,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step180106 : Forces 14 118 16 [1,7,15,6,0,12,10,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step186262 : Forces 14 118 18 [1,7,0,6,15,12,10,9,4,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186263 : Forces 14 118 18 [1,7,17,6,15,12,10,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step186264 : Forces 14 118 18 [1,7,0,6,15,12,10,9,4,17,11,3,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step184497 : Forces 14 118 17 [1,7,0,6,15,12,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step186262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180107 : Forces 14 118 16 [1,7,0,6,15,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184497
  decide +kernel

theorem step180108 : Forces 14 118 16 [1,7,0,6,0,12,10,9,4,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172171 : Forces 14 118 15 [1,7,0,6,0,12,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step180105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180106⟩, True.intro⟩, step180107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157313 : Forces 14 118 14 [1,7,0,6,0,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step172171
  decide +kernel

theorem step125909 : Forces 14 118 13 [1,7,0,6,0,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step157313
  decide +kernel

theorem step125910 : Forces 14 118 13 [1,7,0,6,0,0,10,9,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77868 : Forces 14 118 12 [1,7,0,6,0,0,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125907⟩, True.intro⟩, step125908⟩, step125909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40529 : Forces 14 118 11 [1,7,0,6,0,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77864⟩, True.intro⟩, step77865⟩, step77866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77867⟩, step77868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40530 : Forces 14 118 11 [1,7,0,6,0,0,0,9,4,10,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad22d682a9a2394834518828c2),(167,p 0x6cd5a86ad22d682a99a31482c418820c2),(500,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40531 : Forces 14 118 11 [1,7,0,6,0,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21695 : Forces 14 118 10 [1,7,0,6,0,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40526⟩, True.intro⟩, step40527⟩, step40528⟩, step40529⟩, True.intro⟩, True.intro⟩, step40530⟩, step40531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21696 : Forces 14 118 10 [1,7,0,6,0,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab50d5a4daaaa2394834518828c2),(658,p 0xd9ab50d5a4aaa99e394834518828c2),(132,p 0xd9ab50b5a4aa689a314824418820c2),(526,p 0x89e318c)] ?_
  decide +kernel

theorem step21697 : Forces 14 118 10 [1,7,0,6,0,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd524aa699e39482c518828c2),(555,p 0x6cd524aa699e31482c418820c2),(556,p 0x4cf34529418c6),(555,p 0x44f34529418c6),(556,p 0x2279a294a)] ?_
  decide +kernel

theorem step4904 : Forces 14 118 8 [1,0,7,6,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x1b6cd524baa9a2394818a3162882),(66,p 0x1b6cd524aa699e394818a3162882),(131,p 0x1b6cd524aa699e314814a3122082),(66,p 0x1b6cc524aa699e314814a3122082),(263,p 0x1b54a5249a679a314814a3122082),(264,p 0x36a94a4934cf14a5122082),(65,p 0x36a94a4933cd14a5122082)] ?_
  decide +kernel

theorem step4905 : Forces 14 118 8 [1,0,0,6,7,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(11,p 0x1b6cd524daa992628931079a3082),(723,p 0x1b6cd524baa99062873106962882),(234,p 0x1b6cc524aa699062873105962882),(33,p 0x6ca5289a678c62863105922082),(67,p 0xd5ac9a268c628631048a1082),(89,p 0x1ab59344631838a1082),(67,p 0x1ab5933c631838a1082)] ?_
  decide +kernel

end Pure14L118

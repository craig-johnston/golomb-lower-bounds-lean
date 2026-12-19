import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11630 : Forces 14 118 9 [1,0,0,6,0,7,0,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40532 : Forces 14 118 11 [1,8,0,6,0,7,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step40533 : Forces 14 118 11 [1,8,10,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 101 [(5,p 0x6db35492ea92730f1ca40c51852882942),(3,p 0x6db35492a992730f1ca40c51852882942),(1,p 0x1b6cd524aa649cc3c62902946),(5,p 0xdaa52924d320e61a2948)] ?_
  decide +kernel

theorem step40534 : Forces 14 118 11 [1,8,0,6,10,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step77869 : Forces 14 118 12 [1,8,0,6,0,7,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77870 : Forces 14 118 12 [1,8,11,6,0,7,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step77871 : Forces 14 118 12 [1,8,0,6,11,7,10,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step125911 : Forces 14 118 13 [1,8,0,6,0,7,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125912 : Forces 14 118 13 [1,8,12,6,0,7,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step125913 : Forces 14 118 13 [1,8,0,6,12,7,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step125914 : Forces 14 118 13 [1,8,0,6,0,7,10,11,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125915 : Forces 14 118 13 [1,8,0,6,0,7,10,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77872 : Forces 14 118 12 [1,8,0,6,0,7,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125912⟩, True.intro⟩, step125913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125914⟩, step125915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77873 : Forces 14 118 12 [1,8,0,6,0,7,10,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125916 : Forces 14 118 13 [1,8,0,6,0,7,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125917 : Forces 14 118 13 [1,8,12,6,0,7,10,0,4,0,11,3,2] [] Required := by
  refine priced 10002 [(403,p 0xd9aa495250712830f1ca40c51852882942),(565,p 0x366a9254941c4a0c3c62902946),(645,p 0x152949264a0e21061a3148)] ?_
  decide +kernel

theorem step125918 : Forces 14 118 13 [1,8,0,6,12,7,10,0,4,0,11,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd524a928389418420a34518828c2),(370,p 0x366a9254941c4a0c2c418820c2),(1482,p 0x4210)] ?_
  decide +kernel

theorem step125919 : Forces 14 118 13 [1,8,0,6,0,7,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125920 : Forces 14 118 13 [1,8,0,6,0,7,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77874 : Forces 14 118 12 [1,8,0,6,0,7,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125917⟩, True.intro⟩, step125918⟩, True.intro⟩, True.intro⟩, step125919⟩, True.intro⟩, step125920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40535 : Forces 14 118 11 [1,8,0,6,0,7,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77870⟩, True.intro⟩, step77871⟩, True.intro⟩, True.intro⟩, step77872⟩, True.intro⟩, step77873⟩, step77874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77875 : Forces 14 118 12 [1,8,0,6,0,7,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125921 : Forces 14 118 13 [1,8,11,6,0,7,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step125922 : Forces 14 118 13 [1,8,11,6,12,7,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step125923 : Forces 14 118 13 [1,8,11,6,0,7,12,10,4,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step125924 : Forces 14 118 13 [1,8,11,6,0,7,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step125925 : Forces 14 118 13 [1,8,11,6,0,7,0,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step77876 : Forces 14 118 12 [1,8,11,6,0,7,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125922⟩, True.intro⟩, step125923⟩, True.intro⟩, True.intro⟩, step125924⟩, step125925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77877 : Forces 14 118 12 [1,8,0,6,11,7,0,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step125926 : Forces 14 118 13 [1,8,0,6,0,7,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125927 : Forces 14 118 13 [1,8,12,6,0,7,11,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step125928 : Forces 14 118 13 [1,8,0,6,12,7,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step125929 : Forces 14 118 13 [1,8,0,6,0,7,11,10,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step157314 : Forces 14 118 14 [1,8,0,6,0,7,11,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step157315 : Forces 14 118 14 [1,8,13,6,0,7,11,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step157316 : Forces 14 118 14 [1,8,0,6,13,7,11,10,4,0,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step157317 : Forces 14 118 14 [1,8,0,6,0,7,11,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125930 : Forces 14 118 13 [1,8,0,6,0,7,11,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157315⟩, True.intro⟩, step157316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77878 : Forces 14 118 12 [1,8,0,6,0,7,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125927⟩, True.intro⟩, step125928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125929⟩, step125930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77879 : Forces 14 118 12 [1,8,0,6,0,7,0,10,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step77880 : Forces 14 118 12 [1,8,0,6,0,7,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40536 : Forces 14 118 11 [1,8,0,6,0,7,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77876⟩, True.intro⟩, step77877⟩, True.intro⟩, step77878⟩, True.intro⟩, True.intro⟩, step77879⟩, step77880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40537 : Forces 14 118 11 [1,8,0,6,0,7,0,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step77881 : Forces 14 118 12 [1,8,0,6,0,7,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77882 : Forces 14 118 12 [1,8,11,6,0,7,0,0,4,0,10,3,2] [] Required := by
  refine priced 10001 [(270,p 0x1b35492a992730f1ca40c51852882942),(541,p 0x6cd524aa649cc3c62902946),(1351,p 0x2a52924d11ce61a2948)] ?_
  decide +kernel

theorem step77883 : Forces 14 118 12 [1,8,0,6,11,7,0,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(312,p 0x1b354932a92730939441c834618830c2),(313,p 0x1b35492ea92730839439c834518828c2),(313,p 0x1b35492a992730839439c834518828c2),(312,p 0x2239ce)] ?_
  decide +kernel

theorem step125931 : Forces 14 118 13 [1,8,0,6,0,7,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125932 : Forces 14 118 13 [1,8,12,6,0,7,11,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step125933 : Forces 14 118 13 [1,8,0,6,12,7,11,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step172172 : Forces 14 118 15 [1,8,0,6,0,7,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172173 : Forces 14 118 15 [1,8,14,6,0,7,11,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step172174 : Forces 14 118 15 [1,8,0,6,14,7,11,12,4,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step172175 : Forces 14 118 15 [1,8,0,6,0,7,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step157318 : Forces 14 118 14 [1,8,0,6,0,7,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172173⟩, True.intro⟩, step172174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125934 : Forces 14 118 13 [1,8,0,6,0,7,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157318
  decide +kernel

theorem step125935 : Forces 14 118 13 [1,8,0,6,0,7,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77884 : Forces 14 118 12 [1,8,0,6,0,7,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125932⟩, True.intro⟩, step125933⟩, True.intro⟩, True.intro⟩, step125934⟩, True.intro⟩, step125935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77885 : Forces 14 118 12 [1,8,0,6,0,7,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77886 : Forces 14 118 12 [1,8,0,6,0,7,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40538 : Forces 14 118 11 [1,8,0,6,0,7,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77882⟩, True.intro⟩, step77883⟩, True.intro⟩, step77884⟩, step77885⟩, True.intro⟩, step77886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21698 : Forces 14 118 10 [1,8,0,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40533⟩, True.intro⟩, step40534⟩, True.intro⟩, step40535⟩, step40536⟩, True.intro⟩, step40537⟩, step40538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11631 : Forces 14 118 9 [1,8,0,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21698
  decide +kernel

theorem step11632 : Forces 14 118 9 [1,0,8,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(215,p 0xdb66a926d528e62641481ca31a3082),(753,p 0xdb6629255324e61e314818a3122082),(107,p 0x6d7294926890730d14a4122082),(215,p 0x6d5294926890730d14a4122082),(108,p 0x6d529492678e730d14a4122082)] ?_
  decide +kernel

theorem step11633 : Forces 14 118 9 [1,0,0,6,8,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step11634 : Forces 14 118 9 [1,0,0,6,0,7,8,0,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step21699 : Forces 14 118 10 [1,0,0,6,0,7,0,8,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step77887 : Forces 14 118 12 [1,9,0,6,0,7,0,8,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step77888 : Forces 14 118 12 [1,9,11,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48d520a94731320a40c51862883142),(435,p 0xdb65a9229482649cc3462902946),(434,p 0x36a94a4931ce61a2948),(435,p 0x5ad6)] ?_
  decide +kernel

theorem step77889 : Forces 14 118 12 [1,9,0,6,11,7,0,8,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step77890 : Forces 14 118 12 [1,9,0,6,0,7,11,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(96,p 0x36d9aa48d520628e294626494834618830c2),(385,p 0x36d9aa48d5205a8e294626414834518828c2),(192,p 0xdae529229481a294824418820c2),(962,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step77891 : Forces 14 118 12 [1,9,0,6,0,7,0,8,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step77892 : Forces 14 118 12 [1,9,0,6,0,7,0,8,4,0,11,3,2] [] Required := by
  refine priced 9997 [(588,p 0x1b35491aa41528e626414834618830c2),(196,p 0x1b354914a41324e61e31482c418820c2),(981,p 0x739c18c6),(588,p 0x18c6)] ?_
  decide +kernel

theorem step40539 : Forces 14 118 11 [1,9,0,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77888⟩, True.intro⟩, step77889⟩, True.intro⟩, step77890⟩, True.intro⟩, True.intro⟩, step77891⟩, step77892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21700 : Forces 14 118 10 [1,9,0,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40539
  decide +kernel

theorem step21701 : Forces 14 118 10 [1,0,9,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d4914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step21702 : Forces 14 118 10 [1,0,0,6,9,7,0,8,4,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a41524e61072873906962882),(217,p 0x36529444739838e1882)] ?_
  decide +kernel

theorem step21703 : Forces 14 118 10 [1,0,0,6,0,7,9,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step21704 : Forces 14 118 10 [1,0,0,6,0,7,0,8,4,9,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682a51cc4472906962882),(2,p 0x6cd5a86ad22d682a49cc4472906962882),(1,p 0x6cd5a86ad22d682a49cc4472906922082),(1,p 0x739c38a1082)] ?_
  decide +kernel

theorem step21705 : Forces 14 118 10 [1,0,0,6,0,7,0,8,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step11635 : Forces 14 118 9 [1,0,0,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21700⟩, step21701⟩, True.intro⟩, step21702⟩, True.intro⟩, step21703⟩, True.intro⟩, True.intro⟩, step21704⟩, step21705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11636 : Forces 14 118 9 [1,0,0,6,0,7,0,0,4,8,0,3,2] [] Required := by
  refine priced 49 [(4,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0xd9ab50d5a4aaa49cc3462905922082),(1,p 0x44f1ce60a1082)] ?_
  decide +kernel

theorem step11637 : Forces 14 118 9 [1,0,0,6,0,7,0,0,4,0,8,3,2] [] Required := by
  refine priced 10006 [(132,p 0x6cd524daa49cc4c829079a3082),(263,p 0x6cd524aa649cc3c72906962882),(658,p 0x6cd524aa649cc3c72906922082),(394,p 0x4c739c38a1082),(527,p 0x111ce70a1082),(394,p 0x21080a1082)] ?_
  decide +kernel

theorem step4906 : Forces 14 118 8 [1,0,0,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11631⟩, step11632⟩, True.intro⟩, step11633⟩, True.intro⟩, step11634⟩, step11635⟩, True.intro⟩, step11636⟩, step11637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11638 : Forces 14 118 9 [1,0,0,6,0,0,7,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40540 : Forces 14 118 11 [1,8,0,6,0,0,7,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40541 : Forces 14 118 11 [1,8,10,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step40542 : Forces 14 118 11 [1,8,0,6,10,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db35492a520e4c9314398834518828c2),(1,p 0x6db35492a520e4c831439882c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step77893 : Forces 14 118 12 [1,8,0,6,0,10,7,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77894 : Forces 14 118 12 [1,8,11,6,0,10,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step77895 : Forces 14 118 12 [1,8,0,6,11,10,7,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step125936 : Forces 14 118 13 [1,8,0,6,0,10,7,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125937 : Forces 14 118 13 [1,8,12,6,0,10,7,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step125938 : Forces 14 118 13 [1,8,0,6,12,10,7,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step125939 : Forces 14 118 13 [1,8,0,6,0,10,7,11,4,12,0,3,2] [] Required := by
  refine priced 42 [(3,p 0x6cd5a86ad2316826394834518828c2),(1,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125940 : Forces 14 118 13 [1,8,0,6,0,10,7,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step77896 : Forces 14 118 12 [1,8,0,6,0,10,7,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125937⟩, True.intro⟩, step125938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125939⟩, step125940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77897 : Forces 14 118 12 [1,8,0,6,0,10,7,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125941 : Forces 14 118 13 [1,8,0,6,0,10,7,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125942 : Forces 14 118 13 [1,8,12,6,0,10,7,0,4,0,11,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9aa495250712830f1ca40c51852882942),(851,p 0x36629254941c4a0c3c72902946),(638,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step125943 : Forces 14 118 13 [1,8,0,6,12,10,7,0,4,0,11,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4972907128309414420834518828c2),(1,p 0x6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step125944 : Forces 14 118 13 [1,8,0,6,0,10,7,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125945 : Forces 14 118 13 [1,8,0,6,0,10,7,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77898 : Forces 14 118 12 [1,8,0,6,0,10,7,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125942⟩, True.intro⟩, step125943⟩, True.intro⟩, True.intro⟩, step125944⟩, True.intro⟩, step125945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40543 : Forces 14 118 11 [1,8,0,6,0,10,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77894⟩, True.intro⟩, step77895⟩, True.intro⟩, True.intro⟩, step77896⟩, True.intro⟩, step77897⟩, step77898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40544 : Forces 14 118 11 [1,8,0,6,0,0,7,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step40545 : Forces 14 118 11 [1,8,0,6,0,0,7,0,4,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step77899 : Forces 14 118 12 [1,8,0,6,0,0,7,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step77900 : Forces 14 118 12 [1,8,11,6,0,0,7,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b35492a4a0e4cf1ca40c51852882942),(334,p 0x1b35492a4a0e4cf18a40a51852882942),(1333,p 0x2e52924c941c79a2948)] ?_
  decide +kernel

theorem step77901 : Forces 14 118 12 [1,8,0,6,11,0,7,0,4,0,10,3,2] [] Required := by
  refine priced 9998 [(476,p 0x1b35492e520e4c8314398834518828c2),(476,p 0x1b35492a520e4c8314398834518828c2),(477,p 0x12840631818c6)] ?_
  decide +kernel

theorem step125946 : Forces 14 118 13 [1,8,0,6,0,11,7,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125947 : Forces 14 118 13 [1,8,12,6,0,11,7,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step125948 : Forces 14 118 13 [1,8,0,6,12,11,7,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step172176 : Forces 14 118 15 [1,8,0,6,0,11,7,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172177 : Forces 14 118 15 [1,8,14,6,0,11,7,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step186265 : Forces 14 118 18 [1,8,0,6,14,11,7,12,4,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186266 : Forces 14 118 18 [1,8,17,6,14,11,7,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step186267 : Forces 14 118 18 [1,8,0,6,14,11,7,12,4,17,10,3,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step184498 : Forces 14 118 17 [1,8,0,6,14,11,7,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180109 : Forces 14 118 16 [1,8,0,6,14,11,7,12,4,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step184498
  decide +kernel

theorem step172178 : Forces 14 118 15 [1,8,0,6,14,11,7,12,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step180109
  decide +kernel

theorem step172179 : Forces 14 118 15 [1,8,0,6,0,11,7,12,4,14,10,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step157319 : Forces 14 118 14 [1,8,0,6,0,11,7,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step172176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172177⟩, True.intro⟩, step172178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125949 : Forces 14 118 13 [1,8,0,6,0,11,7,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step157319
  decide +kernel

theorem step125950 : Forces 14 118 13 [1,8,0,6,0,11,7,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77902 : Forces 14 118 12 [1,8,0,6,0,11,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125947⟩, True.intro⟩, step125948⟩, True.intro⟩, True.intro⟩, step125949⟩, True.intro⟩, step125950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77903 : Forces 14 118 12 [1,8,0,6,0,0,7,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77904 : Forces 14 118 12 [1,8,0,6,0,0,7,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40546 : Forces 14 118 11 [1,8,0,6,0,0,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77900⟩, True.intro⟩, step77901⟩, step77902⟩, True.intro⟩, step77903⟩, True.intro⟩, step77904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21706 : Forces 14 118 10 [1,8,0,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40541⟩, True.intro⟩, step40542⟩, step40543⟩, True.intro⟩, step40544⟩, True.intro⟩, step40545⟩, step40546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11639 : Forces 14 118 9 [1,8,0,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21706
  decide +kernel

theorem step11640 : Forces 14 118 9 [1,0,8,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step11641 : Forces 14 118 9 [1,0,0,6,8,0,7,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(112,p 0xdb66a925ca41c99262883107962882),(675,p 0xdb66a925ca41c99062873106962882),(112,p 0xdb66a9254a41c99062873106962882),(225,p 0x1b294a264a0e3c631448e1882),(449,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11642 : Forces 14 118 9 [1,0,0,6,0,8,7,0,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11643 : Forces 14 118 9 [1,0,0,6,0,0,7,8,4,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11644 : Forces 14 118 9 [1,0,0,6,0,0,7,0,4,8,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a4b9483954472906962882),(3,p 0xd9ab50d5a4b9483934472906962882),(1,p 0xd9ab50d5a4b9483933c72904922082)] ?_
  decide +kernel

theorem step11645 : Forces 14 118 9 [1,0,0,6,0,0,7,0,4,0,8,3,2] [] Required := by
  refine priced 10002 [(323,p 0x6cd524b9483934472906962882),(161,p 0x6cd524b9483933c72905962882),(484,p 0x6cd524a9283933c72905922082),(161,p 0x54a524992838f2c529048e1882),(1290,p 0x421034529438a1082)] ?_
  decide +kernel

theorem step4907 : Forces 14 118 8 [1,0,0,6,0,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11639⟩, step11640⟩, True.intro⟩, step11641⟩, step11642⟩, True.intro⟩, step11643⟩, True.intro⟩, step11644⟩, step11645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11646 : Forces 14 118 9 [1,0,0,6,0,0,0,7,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a905534472906962882),(2,p 0x1b6ca52452904d13c62904922082),(2,p 0xd94a5113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40547 : Forces 14 118 11 [1,8,0,6,0,0,0,7,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step40548 : Forces 14 118 11 [1,8,10,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(270,p 0x6db35491aa4154d11ca40c51862883142),(271,p 0x6db354916a4134cf18a40c51852882942),(1081,p 0xdaa529229482679a2948),(270,p 0x6d529492679a2948)] ?_
  decide +kernel

theorem step40549 : Forces 14 118 11 [1,8,0,6,10,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(291,p 0x6db35491aa4154c9314418834618830c2),(407,p 0x6db35491aa4154c9314418834518828c2),(116,p 0x6d9294914a41344731431882c518828c2),(349,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step125951 : Forces 14 118 13 [1,8,0,6,0,10,0,7,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125952 : Forces 14 118 13 [1,8,12,6,0,10,0,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(159,p 0x36d9aa48d520a94731320a40c51862883142),(476,p 0x36d9aa48d520a9273111ca40c51852882942),(794,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step125953 : Forces 14 118 13 [1,8,0,6,12,10,0,7,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520a94730939441c834618830c2),(715,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step157320 : Forces 14 118 14 [1,8,0,6,0,10,12,7,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step157321 : Forces 14 118 14 [1,8,13,6,0,10,12,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step157322 : Forces 14 118 14 [1,8,0,6,13,10,12,7,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step157323 : Forces 14 118 14 [1,8,0,6,0,10,12,7,4,13,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad2356826394834518828c2)] ?_
  decide +kernel

theorem step172180 : Forces 14 118 15 [1,8,0,6,0,10,12,7,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172181 : Forces 14 118 15 [1,8,14,6,0,10,12,7,4,0,13,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step172182 : Forces 14 118 15 [1,8,0,6,14,10,12,7,4,0,13,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step172183 : Forces 14 118 15 [1,8,0,6,0,10,12,7,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157324 : Forces 14 118 14 [1,8,0,6,0,10,12,7,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172181⟩, True.intro⟩, step172182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125954 : Forces 14 118 13 [1,8,0,6,0,10,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157321⟩, True.intro⟩, step157322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157323⟩, step157324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125955 : Forces 14 118 13 [1,8,0,6,0,10,0,7,4,12,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad435691ab41528e626414834518828c2),(166,p 0x366ad435691ab41524e61e31482c418820c2)] ?_
  decide +kernel

theorem step157325 : Forces 14 118 14 [1,8,0,6,0,10,0,7,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step157326 : Forces 14 118 14 [1,8,13,6,0,10,0,7,4,0,12,3,2] [] Required := by
  refine priced 9996 [(106,p 0xd9aa48d520a92731320a40c51862883142),(532,p 0xd9aa48d520a9273111ca40c51852882942),(851,p 0xa94a4931ce61a2948)] ?_
  decide +kernel

theorem step157327 : Forces 14 118 14 [1,8,0,6,13,10,0,7,4,0,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834518828c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step172184 : Forces 14 118 15 [1,8,0,6,0,10,13,7,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172185 : Forces 14 118 15 [1,8,14,6,0,10,13,7,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step172186 : Forces 14 118 15 [1,8,0,6,14,10,13,7,4,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step172187 : Forces 14 118 15 [1,8,0,6,0,10,13,7,4,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step157328 : Forces 14 118 14 [1,8,0,6,0,10,13,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172185⟩, True.intro⟩, step172186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157329 : Forces 14 118 14 [1,8,0,6,0,10,0,7,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125956 : Forces 14 118 13 [1,8,0,6,0,10,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step157325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157326⟩, True.intro⟩, step157327⟩, True.intro⟩, step157328⟩, True.intro⟩, True.intro⟩, step157329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77905 : Forces 14 118 12 [1,8,0,6,0,10,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125952⟩, True.intro⟩, step125953⟩, True.intro⟩, step125954⟩, True.intro⟩, True.intro⟩, step125955⟩, step125956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40550 : Forces 14 118 11 [1,8,0,6,0,10,0,7,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step77905
  decide +kernel

theorem step40551 : Forces 14 118 11 [1,8,0,6,0,0,10,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step40552 : Forces 14 118 11 [1,8,0,6,0,0,0,7,4,10,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad22d682a9a2394834518828c2),(167,p 0x6cd5a86ad22d682a99a31482c418820c2),(500,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40553 : Forces 14 118 11 [1,8,0,6,0,0,0,7,4,0,10,3,2] [] Required := by
  refine priced 9997 [(263,p 0x366a9235482a9a6394834518828c2),(395,p 0x366a9235482a99e31482c518828c2),(131,p 0x366a922d482a99e31482c418820c2),(2895,p 0xf34529418c6)] ?_
  decide +kernel

theorem step21707 : Forces 14 118 10 [1,8,0,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40548⟩, True.intro⟩, step40549⟩, step40550⟩, step40551⟩, True.intro⟩, True.intro⟩, step40552⟩, step40553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11647 : Forces 14 118 9 [1,8,0,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21707
  decide +kernel

theorem step11648 : Forces 14 118 9 [1,0,8,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(560,p 0xdb66a922d482a9a2394818a3162882),(130,p 0xdb66a922d482a99e314818a3162882),(517,p 0xdae529229482689a294814a3122082),(259,p 0x36529444f18a50e1882),(86,p 0xd94a50d14a50e1882)] ?_
  decide +kernel

theorem step11649 : Forces 14 118 9 [1,0,0,6,8,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(139,p 0xdb66a9235482a992628931079a3082),(8,p 0xdb66a9231482a990628831069a3082),(726,p 0xdb66a922d482a99062873106962882),(8,p 0xdb66a922d482699062873106962882),(31,p 0xd94a5133463145922082),(270,p 0x6ad644631848a1082)] ?_
  decide +kernel

theorem step11650 : Forces 14 118 9 [1,0,0,6,0,8,0,7,4,0,0,3,2] [] Required := by
  refine priced 10003 [(444,p 0xdb66a9235482a51cc4c829069a3082),(223,p 0xdb66a9235482a49cc4472906962882),(222,p 0xdae529229482649cc3462904922082),(667,p 0x16b58739c38a1082),(444,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step11651 : Forces 14 118 9 [1,0,0,6,0,0,8,7,4,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11652 : Forces 14 118 9 [1,0,0,6,0,0,0,7,4,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0xd9ab50d5a462d05534482906962882),(416,p 0x6cd5a862d24d33c72905922082),(417,p 0x3662d44d13462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11653 : Forces 14 118 9 [1,0,0,6,0,0,0,7,4,0,8,3,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step4908 : Forces 14 118 8 [1,0,0,6,0,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11647⟩, step11648⟩, True.intro⟩, step11649⟩, step11650⟩, step11651⟩, True.intro⟩, True.intro⟩, step11652⟩, step11653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4909 : Forces 14 118 8 [1,0,0,6,0,0,0,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a1ab4975534472906962882),(257,p 0x1b356a1ab4955533c62905922082),(256,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step4910 : Forces 14 118 8 [1,0,0,6,0,0,0,0,4,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xd9aa4975534472906962882),(1,p 0xd9aa4954d33c62905922082),(3,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step4911 : Forces 14 118 8 [1,0,0,0,6,0,0,0,4,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755320c51e6962882),(2,p 0x36d94a4954d11cc51a4922082),(2,p 0xd94a51344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38088 : Forces 14 118 11 [1,7,6,0,4,0,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step38089 : Forces 14 118 11 [1,7,6,10,4,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step38090 : Forces 14 118 11 [1,7,6,0,4,10,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step72030 : Forces 14 118 12 [1,7,6,0,4,0,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72031 : Forces 14 118 12 [1,7,6,11,4,0,10,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72032 : Forces 14 118 12 [1,7,6,0,4,11,10,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa495290712830941478c41862083102),(385,p 0x6ca5284210),(1923,p 0x5ca5284210)] ?_
  decide +kernel

theorem step119060 : Forces 14 118 13 [1,7,6,0,4,0,10,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119061 : Forces 14 118 13 [1,7,6,12,4,0,10,11,9,0,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step178873 : Forces 14 118 16 [1,7,6,0,4,12,10,11,9,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178874 : Forces 14 118 16 [1,7,6,15,4,12,10,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step185949 : Forces 14 118 18 [1,7,6,0,4,12,10,11,9,15,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185950 : Forces 14 118 18 [1,7,6,17,4,12,10,11,9,15,0,3,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step185951 : Forces 14 118 18 [1,7,6,0,4,12,10,11,9,15,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183922 : Forces 14 118 17 [1,7,6,0,4,12,10,11,9,15,0,3,2] [] Required := by
  refine splitGap ?_ step185949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178875 : Forces 14 118 16 [1,7,6,0,4,12,10,11,9,15,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183922
  decide +kernel

theorem step178876 : Forces 14 118 16 [1,7,6,0,4,12,10,11,9,0,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170059 : Forces 14 118 15 [1,7,6,0,4,12,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step178873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178875⟩, step178876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153359 : Forces 14 118 14 [1,7,6,0,4,12,10,11,9,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170059
  decide +kernel

theorem step119062 : Forces 14 118 13 [1,7,6,0,4,12,10,11,9,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153359
  decide +kernel

theorem step119063 : Forces 14 118 13 [1,7,6,0,4,0,10,11,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119064 : Forces 14 118 13 [1,7,6,0,4,0,10,11,9,0,12,3,2] [] Required := by
  refine priced 10000 [(769,p 0xd9aa48a520528e44831468a41852082902),(257,p 0x14a50d18c5162906),(2051,p 0x52943463142108)] ?_
  decide +kernel

theorem step72033 : Forces 14 118 12 [1,7,6,0,4,0,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119061⟩, True.intro⟩, step119062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119063⟩, step119064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119065 : Forces 14 118 13 [1,7,6,0,4,0,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119066 : Forces 14 118 13 [1,7,6,12,4,0,10,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step119067 : Forces 14 118 13 [1,7,6,0,4,12,10,0,9,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830841478c41852082902),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step178877 : Forces 14 118 16 [1,7,6,0,4,0,10,12,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178878 : Forces 14 118 16 [1,7,6,15,4,0,10,12,9,11,0,3,2] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step183923 : Forces 14 118 17 [1,7,6,0,4,15,10,12,9,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183924 : Forces 14 118 17 [1,7,6,16,4,15,10,12,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step183925 : Forces 14 118 17 [1,7,6,0,4,15,10,12,9,11,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178879 : Forces 14 118 16 [1,7,6,0,4,15,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step183923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178880 : Forces 14 118 16 [1,7,6,0,4,0,10,12,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170060 : Forces 14 118 15 [1,7,6,0,4,0,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step178877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178878⟩, True.intro⟩, step178879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153360 : Forces 14 118 14 [1,7,6,0,4,0,10,12,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170060
  decide +kernel

theorem step119068 : Forces 14 118 13 [1,7,6,0,4,0,10,12,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153360
  decide +kernel

theorem step119069 : Forces 14 118 13 [1,7,6,0,4,0,10,0,9,11,12,3,2] [] Required := by
  refine priced 10000 [(435,p 0x2a4a0e44831468a41852082902),(869,p 0x990838f1cc5162106),(1739,p 0x42103463142908),(2609,p 0x4210)] ?_
  decide +kernel

theorem step72034 : Forces 14 118 12 [1,7,6,0,4,0,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step119065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119066⟩, True.intro⟩, step119067⟩, True.intro⟩, step119068⟩, True.intro⟩, True.intro⟩, step119069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72035 : Forces 14 118 12 [1,7,6,0,4,0,10,0,9,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38091 : Forces 14 118 11 [1,7,6,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72031⟩, True.intro⟩, step72032⟩, True.intro⟩, step72033⟩, True.intro⟩, step72034⟩, step72035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72036 : Forces 14 118 12 [1,7,6,0,4,0,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step72037 : Forces 14 118 12 [1,7,6,11,4,0,0,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step72038 : Forces 14 118 12 [1,7,6,0,4,11,0,10,9,0,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x36d9aa48b520a92730939478c41862083102),(715,p 0xc94a50739c2108),(1428,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step119070 : Forces 14 118 13 [1,7,6,0,4,0,11,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119071 : Forces 14 118 13 [1,7,6,12,4,0,11,10,9,0,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step178881 : Forces 14 118 16 [1,7,6,0,4,12,11,10,9,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178882 : Forces 14 118 16 [1,7,6,15,4,12,11,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185952 : Forces 14 118 18 [1,7,6,0,4,12,11,10,9,15,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185953 : Forces 14 118 18 [1,7,6,17,4,12,11,10,9,15,0,3,2] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step185954 : Forces 14 118 18 [1,7,6,0,4,12,11,10,9,15,17,3,2] [] Required := by
  refine collision 4 8 9 13 37 ?_
  decide +kernel

theorem step183926 : Forces 14 118 17 [1,7,6,0,4,12,11,10,9,15,0,3,2] [] Required := by
  refine splitGap ?_ step185952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178883 : Forces 14 118 16 [1,7,6,0,4,12,11,10,9,15,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183926
  decide +kernel

theorem step178884 : Forces 14 118 16 [1,7,6,0,4,12,11,10,9,0,15,3,2] [] Required := by
  refine priced 4 [(1,p 0x152949162106),(1,p 0x54a5242108)] ?_
  decide +kernel

theorem step170061 : Forces 14 118 15 [1,7,6,0,4,12,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step178881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178883⟩, step178884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153361 : Forces 14 118 14 [1,7,6,0,4,12,11,10,9,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170061
  decide +kernel

theorem step119072 : Forces 14 118 13 [1,7,6,0,4,12,11,10,9,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153361
  decide +kernel

theorem step119073 : Forces 14 118 13 [1,7,6,0,4,0,11,10,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119074 : Forces 14 118 13 [1,7,6,0,4,0,11,10,9,0,12,3,2] [] Required := by
  refine priced 10000 [(769,p 0xd9aa48a520528e44831468a41852082902),(257,p 0x14a50d18c5162906),(2051,p 0x52943463142108)] ?_
  decide +kernel

theorem step72039 : Forces 14 118 12 [1,7,6,0,4,0,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119071⟩, True.intro⟩, step119072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119073⟩, step119074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119075 : Forces 14 118 13 [1,7,6,0,4,0,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step119076 : Forces 14 118 13 [1,7,6,12,4,0,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 30 ?_
  decide +kernel

theorem step119077 : Forces 14 118 13 [1,7,6,0,4,12,0,10,9,11,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a92730939478c41862083102),(769,p 0xb5ac39ce),(770,p 0x39ce)] ?_
  decide +kernel

theorem step178885 : Forces 14 118 16 [1,7,6,0,4,0,12,10,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178886 : Forces 14 118 16 [1,7,6,15,4,0,12,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178887 : Forces 14 118 16 [1,7,6,0,4,15,12,10,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step178888 : Forces 14 118 16 [1,7,6,0,4,0,12,10,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170062 : Forces 14 118 15 [1,7,6,0,4,0,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step178885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178886⟩, True.intro⟩, step178887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153362 : Forces 14 118 14 [1,7,6,0,4,0,12,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170062
  decide +kernel

theorem step119078 : Forces 14 118 13 [1,7,6,0,4,0,12,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153362
  decide +kernel

theorem step119079 : Forces 14 118 13 [1,7,6,0,4,0,0,10,9,11,12,3,2] [] Required := by
  refine priced 9998 [(545,p 0x154c931478c41852082902),(364,p 0x1344831468a41852082902),(303,p 0x113c73142908),(121,p 0x113463142108)] ?_
  decide +kernel

theorem step72040 : Forces 14 118 12 [1,7,6,0,4,0,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step119075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119076⟩, True.intro⟩, step119077⟩, step119078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72041 : Forces 14 118 12 [1,7,6,0,4,0,0,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38092 : Forces 14 118 11 [1,7,6,0,4,0,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72037⟩, True.intro⟩, step72038⟩, step72039⟩, True.intro⟩, True.intro⟩, step72040⟩, step72041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38093 : Forces 14 118 11 [1,7,6,0,4,0,0,0,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad255544831468c41852082902),(1,p 0xb5ac89e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step38094 : Forces 14 118 11 [1,7,6,0,4,0,0,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20448 : Forces 14 118 10 [1,7,6,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38089⟩, True.intro⟩, step38090⟩, step38091⟩, step38092⟩, True.intro⟩, step38093⟩, step38094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38095 : Forces 14 118 11 [1,7,6,0,4,0,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step38096 : Forces 14 118 11 [1,7,6,10,4,0,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step38097 : Forces 14 118 11 [1,7,6,0,4,10,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step72042 : Forces 14 118 12 [1,7,6,0,4,0,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72043 : Forces 14 118 12 [1,7,6,11,4,0,10,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72044 : Forces 14 118 12 [1,7,6,0,4,11,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x366ad46d5290712830941478c41862083102),(571,p 0x366ad4655250710830841478c41852082902),(2857,p 0x2d6b264210)] ?_
  decide +kernel

theorem step119080 : Forces 14 118 13 [1,7,6,0,4,0,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119081 : Forces 14 118 13 [1,7,6,12,4,0,10,11,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119082 : Forces 14 118 13 [1,7,6,0,4,12,10,11,0,9,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step119083 : Forces 14 118 13 [1,7,6,0,4,0,10,11,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119084 : Forces 14 118 13 [1,7,6,0,4,0,10,11,0,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72045 : Forces 14 118 12 [1,7,6,0,4,0,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119081⟩, True.intro⟩, step119082⟩, True.intro⟩, True.intro⟩, step119083⟩, True.intro⟩, step119084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72046 : Forces 14 118 12 [1,7,6,0,4,0,10,0,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a520e44831468c41852082902),(1,p 0x16b588420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step72047 : Forces 14 118 12 [1,7,6,0,4,0,10,0,0,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38098 : Forces 14 118 11 [1,7,6,0,4,0,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72043⟩, True.intro⟩, step72044⟩, True.intro⟩, step72045⟩, step72046⟩, True.intro⟩, step72047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72048 : Forces 14 118 12 [1,7,6,0,4,0,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72049 : Forces 14 118 12 [1,7,6,11,4,0,0,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step72050 : Forces 14 118 12 [1,7,6,0,4,11,0,10,0,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad45ca4a0990730839468c41852082902),(3,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step119085 : Forces 14 118 13 [1,7,6,0,4,0,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119086 : Forces 14 118 13 [1,7,6,12,4,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119087 : Forces 14 118 13 [1,7,6,0,4,12,11,10,0,9,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step119088 : Forces 14 118 13 [1,7,6,0,4,0,11,10,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119089 : Forces 14 118 13 [1,7,6,0,4,0,11,10,0,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72051 : Forces 14 118 12 [1,7,6,0,4,0,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119086⟩, True.intro⟩, step119087⟩, True.intro⟩, True.intro⟩, step119088⟩, True.intro⟩, step119089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72052 : Forces 14 118 12 [1,7,6,0,4,0,0,10,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41544831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step72053 : Forces 14 118 12 [1,7,6,0,4,0,0,10,0,9,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38099 : Forces 14 118 11 [1,7,6,0,4,0,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72049⟩, True.intro⟩, step72050⟩, step72051⟩, True.intro⟩, step72052⟩, True.intro⟩, step72053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38100 : Forces 14 118 11 [1,7,6,0,4,0,0,0,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad255544831468c41852082902),(1,p 0xb5ac89e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step38101 : Forces 14 118 11 [1,7,6,0,4,0,0,0,0,9,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20449 : Forces 14 118 10 [1,7,6,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38096⟩, True.intro⟩, step38097⟩, step38098⟩, step38099⟩, step38100⟩, True.intro⟩, step38101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20450 : Forces 14 118 10 [1,7,6,0,4,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step4639 : Forces 14 118 8 [1,0,6,7,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5d54c8314398818c3162882),(2,p 0xdb6aaa9a2398a18c4122082),(2,p 0x6d54d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10862 : Forces 14 118 9 [1,0,6,0,4,7,0,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f1883162882),(2,p 0x1b6d555320e60e728d1083122082),(2,p 0x36aa69a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10863 : Forces 14 118 9 [1,8,6,0,4,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0xdb6daa992730939478c41862083102),(290,p 0xdb6daa990730839468c41852082902),(145,p 0xdb6aaa990730839468c41852082902),(2608,p 0xbaa9a239ce),(435,p 0x4210)] ?_
  decide +kernel

theorem step10864 : Forces 14 118 9 [1,0,6,8,4,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6d754939841ca1ce4162882),(2,p 0x36daaaa641cc1ce5122082),(2,p 0x1b5534d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10865 : Forces 14 118 9 [1,0,6,0,4,7,8,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step20451 : Forces 14 118 10 [1,0,6,0,4,7,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20452 : Forces 14 118 10 [1,9,6,0,4,7,0,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x6db6cb4a0a92730939478c41862083102),(435,p 0x6db5ca4a0990730839468c41852082902),(434,p 0x195494a439ce),(1739,p 0x175494a439ce)] ?_
  decide +kernel

theorem step20453 : Forces 14 118 10 [1,0,6,9,4,7,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20454 : Forces 14 118 10 [1,0,6,0,4,7,9,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20455 : Forces 14 118 10 [1,0,6,0,4,7,0,8,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20456 : Forces 14 118 10 [1,0,6,0,4,7,0,8,0,9,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x6cd5a8d9a941524e61272911c831a3082),(139,p 0x6cd5a8d9a941524e612728f18831a3082),(277,p 0x6cd5a8a94941120e610728d14830e1882),(278,p 0x1b356a2a525044839839ca14840e1882),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step20457 : Forces 14 118 10 [1,0,6,0,4,7,0,8,0,0,9,3,2] [] Required := by
  refine priced 9999 [(91,p 0x36d9a941524e612728f1c831a3082),(636,p 0x36d96941324e610728d1883162882),(91,p 0x36a92941120e610728d14830e1882),(182,p 0x36a92941120e60e728d14830e1882),(91,p 0x36a92941120e60e728b14830e1882),(636,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step10866 : Forces 14 118 9 [1,0,6,0,4,7,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20452⟩, True.intro⟩, step20453⟩, True.intro⟩, True.intro⟩, step20454⟩, True.intro⟩, step20455⟩, step20456⟩, step20457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10867 : Forces 14 118 9 [1,0,6,0,4,7,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step10868 : Forces 14 118 9 [1,0,6,0,4,7,0,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(493,p 0xd9ab51b6d528e612728f1c831a3082),(73,p 0xd9ab51b55320e610728d1883162882),(474,p 0xd9ab5154d120e60e728d14830e1882),(18,p 0x16b59344f1ce60e1882),(566,p 0x5ad64d11ce70e1882),(18,p 0x4d11ce70e1882),(92,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step10869 : Forces 14 118 9 [1,0,6,0,4,7,0,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step4640 : Forces 14 118 8 [1,0,6,0,4,7,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10863⟩, True.intro⟩, step10864⟩, True.intro⟩, True.intro⟩, step10865⟩, step10866⟩, step10867⟩, step10868⟩, step10869⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38074 : Forces 14 118 11 [1,7,6,0,4,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step38075 : Forces 14 118 11 [1,7,6,10,4,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step38076 : Forces 14 118 11 [1,7,6,0,4,10,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step71994 : Forces 14 118 12 [1,7,6,0,4,0,9,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step71995 : Forces 14 118 12 [1,7,6,11,4,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step71996 : Forces 14 118 12 [1,7,6,0,4,11,9,10,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step118995 : Forces 14 118 13 [1,7,6,0,4,0,9,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118996 : Forces 14 118 13 [1,7,6,12,4,0,9,10,11,0,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step118997 : Forces 14 118 13 [1,7,6,0,4,12,9,10,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178825 : Forces 14 118 16 [1,7,6,0,4,0,9,10,11,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178826 : Forces 14 118 16 [1,7,6,15,4,0,9,10,11,12,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step178827 : Forces 14 118 16 [1,7,6,0,4,15,9,10,11,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step178828 : Forces 14 118 16 [1,7,6,0,4,0,9,10,11,12,15,3,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step170047 : Forces 14 118 15 [1,7,6,0,4,0,9,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step178825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178826⟩, True.intro⟩, step178827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153347 : Forces 14 118 14 [1,7,6,0,4,0,9,10,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170047
  decide +kernel

theorem step118998 : Forces 14 118 13 [1,7,6,0,4,0,9,10,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153347
  decide +kernel

theorem step118999 : Forces 14 118 13 [1,7,6,0,4,0,9,10,11,0,12,3,2] [] Required := by
  refine priced 8 [(1,p 0x6ca52452903c731458a41842082102),(2,p 0x52943463142108)] ?_
  decide +kernel

theorem step71997 : Forces 14 118 12 [1,7,6,0,4,0,9,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118996⟩, True.intro⟩, step118997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118998⟩, step118999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119000 : Forces 14 118 13 [1,7,6,0,4,0,9,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119001 : Forces 14 118 13 [1,7,6,12,4,0,9,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119002 : Forces 14 118 13 [1,7,6,0,4,12,9,10,0,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8a94940949c68a41852082902),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step178829 : Forces 14 118 16 [1,7,6,0,4,0,9,10,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178830 : Forces 14 118 16 [1,7,6,15,4,0,9,10,12,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step178831 : Forces 14 118 16 [1,7,6,0,4,15,9,10,12,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step178832 : Forces 14 118 16 [1,7,6,0,4,0,9,10,12,11,15,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step170048 : Forces 14 118 15 [1,7,6,0,4,0,9,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step178829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178830⟩, True.intro⟩, step178831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153348 : Forces 14 118 14 [1,7,6,0,4,0,9,10,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170048
  decide +kernel

theorem step119003 : Forces 14 118 13 [1,7,6,0,4,0,9,10,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153348
  decide +kernel

theorem step119004 : Forces 14 118 13 [1,7,6,0,4,0,9,10,0,11,12,3,2] [] Required := by
  refine priced 11 [(1,p 0x6ca4a04a4e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step71998 : Forces 14 118 12 [1,7,6,0,4,0,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119001⟩, True.intro⟩, step119002⟩, True.intro⟩, True.intro⟩, step119003⟩, True.intro⟩, step119004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71999 : Forces 14 118 12 [1,7,6,0,4,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38077 : Forces 14 118 11 [1,7,6,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71995⟩, True.intro⟩, step71996⟩, True.intro⟩, True.intro⟩, step71997⟩, step71998⟩, step71999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72000 : Forces 14 118 12 [1,7,6,0,4,0,9,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72001 : Forces 14 118 12 [1,7,6,11,4,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72002 : Forces 14 118 12 [1,7,6,0,4,11,9,0,10,0,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x36d9aa495290712830941478e41862083102),(344,p 0xd94a5084202108),(2759,p 0x5ca5284210)] ?_
  decide +kernel

theorem step119005 : Forces 14 118 13 [1,7,6,0,4,0,9,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119006 : Forces 14 118 13 [1,7,6,12,4,0,9,11,10,0,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step119007 : Forces 14 118 13 [1,7,6,0,4,12,9,11,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178833 : Forces 14 118 16 [1,7,6,0,4,0,9,11,10,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178834 : Forces 14 118 16 [1,7,6,15,4,0,9,11,10,12,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step183910 : Forces 14 118 17 [1,7,6,0,4,15,9,11,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183911 : Forces 14 118 17 [1,7,6,16,4,15,9,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step183912 : Forces 14 118 17 [1,7,6,0,4,15,9,11,10,12,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178835 : Forces 14 118 16 [1,7,6,0,4,15,9,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step183910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178836 : Forces 14 118 16 [1,7,6,0,4,0,9,11,10,12,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170049 : Forces 14 118 15 [1,7,6,0,4,0,9,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step178833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178834⟩, True.intro⟩, step178835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153349 : Forces 14 118 14 [1,7,6,0,4,0,9,11,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170049
  decide +kernel

theorem step119008 : Forces 14 118 13 [1,7,6,0,4,0,9,11,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153349
  decide +kernel

theorem step119009 : Forces 14 118 13 [1,7,6,0,4,0,9,11,10,0,12,3,2] [] Required := by
  refine priced 10000 [(769,p 0xd9aa48a520528e44831468a41852082902),(257,p 0x14a50d18c5162906),(2051,p 0x52943463142108)] ?_
  decide +kernel

theorem step72003 : Forces 14 118 12 [1,7,6,0,4,0,9,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119006⟩, True.intro⟩, step119007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119008⟩, step119009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119010 : Forces 14 118 13 [1,7,6,0,4,0,9,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119011 : Forces 14 118 13 [1,7,6,12,4,0,9,0,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step119012 : Forces 14 118 13 [1,7,6,0,4,12,9,0,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step119013 : Forces 14 118 13 [1,7,6,0,4,0,9,12,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119014 : Forces 14 118 13 [1,7,6,0,4,0,9,0,10,11,12,3,2] [] Required := by
  refine priced 10000 [(435,p 0x2a4a0e44831468a41852082902),(869,p 0x990838f1cc5162106),(1739,p 0x42103463142908),(2609,p 0x4210)] ?_
  decide +kernel

theorem step72004 : Forces 14 118 12 [1,7,6,0,4,0,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119011⟩, True.intro⟩, step119012⟩, True.intro⟩, step119013⟩, True.intro⟩, True.intro⟩, step119014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72005 : Forces 14 118 12 [1,7,6,0,4,0,9,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38078 : Forces 14 118 11 [1,7,6,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72001⟩, True.intro⟩, step72002⟩, True.intro⟩, step72003⟩, True.intro⟩, step72004⟩, step72005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72006 : Forces 14 118 12 [1,7,6,0,4,0,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72007 : Forces 14 118 12 [1,7,6,11,4,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72008 : Forces 14 118 12 [1,7,6,0,4,11,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x366ad46d5290712830941478c41862083102),(571,p 0x366ad4655250710830841478c41852082902),(2857,p 0x2d6b264210)] ?_
  decide +kernel

theorem step119015 : Forces 14 118 13 [1,7,6,0,4,0,9,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119016 : Forces 14 118 13 [1,7,6,12,4,0,9,11,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119017 : Forces 14 118 13 [1,7,6,0,4,12,9,11,0,10,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step178837 : Forces 14 118 16 [1,7,6,0,4,0,9,11,12,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178838 : Forces 14 118 16 [1,7,6,15,4,0,9,11,12,10,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step183913 : Forces 14 118 17 [1,7,6,0,4,15,9,11,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183914 : Forces 14 118 17 [1,7,6,16,4,15,9,11,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step183915 : Forces 14 118 17 [1,7,6,0,4,15,9,11,12,10,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step178839 : Forces 14 118 16 [1,7,6,0,4,15,9,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step183913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178840 : Forces 14 118 16 [1,7,6,0,4,0,9,11,12,10,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170050 : Forces 14 118 15 [1,7,6,0,4,0,9,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step178837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178838⟩, True.intro⟩, step178839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153350 : Forces 14 118 14 [1,7,6,0,4,0,9,11,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170050
  decide +kernel

theorem step119018 : Forces 14 118 13 [1,7,6,0,4,0,9,11,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153350
  decide +kernel

theorem step119019 : Forces 14 118 13 [1,7,6,0,4,0,9,11,0,10,12,3,2] [] Required := by
  refine priced 11 [(1,p 0x6ca4a04a4e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step72009 : Forces 14 118 12 [1,7,6,0,4,0,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119016⟩, True.intro⟩, step119017⟩, True.intro⟩, True.intro⟩, step119018⟩, True.intro⟩, step119019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119020 : Forces 14 118 13 [1,7,6,0,4,0,9,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119021 : Forces 14 118 13 [1,7,6,12,4,0,9,0,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step119022 : Forces 14 118 13 [1,7,6,0,4,12,9,0,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step119023 : Forces 14 118 13 [1,7,6,0,4,0,9,12,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119024 : Forces 14 118 13 [1,7,6,0,4,0,9,0,11,10,12,3,2] [] Required := by
  refine priced 10000 [(435,p 0x2a4a0e44831468a41852082902),(869,p 0x990838f1cc5162106),(1739,p 0x42103463142908),(2609,p 0x4210)] ?_
  decide +kernel

theorem step72010 : Forces 14 118 12 [1,7,6,0,4,0,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119021⟩, True.intro⟩, step119022⟩, True.intro⟩, step119023⟩, True.intro⟩, True.intro⟩, step119024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72011 : Forces 14 118 12 [1,7,6,0,4,0,9,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38079 : Forces 14 118 11 [1,7,6,0,4,0,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72007⟩, True.intro⟩, step72008⟩, True.intro⟩, step72009⟩, step72010⟩, True.intro⟩, step72011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38080 : Forces 14 118 11 [1,7,6,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20446 : Forces 14 118 10 [1,7,6,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38075⟩, True.intro⟩, step38076⟩, True.intro⟩, step38077⟩, step38078⟩, step38079⟩, step38080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38081 : Forces 14 118 11 [1,7,6,0,4,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step38082 : Forces 14 118 11 [1,7,6,10,4,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step38083 : Forces 14 118 11 [1,7,6,0,4,10,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step72012 : Forces 14 118 12 [1,7,6,0,4,0,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72013 : Forces 14 118 12 [1,7,6,11,4,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72014 : Forces 14 118 12 [1,7,6,0,4,11,10,9,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step119025 : Forces 14 118 13 [1,7,6,0,4,0,10,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119026 : Forces 14 118 13 [1,7,6,12,4,0,10,9,11,0,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step178841 : Forces 14 118 16 [1,7,6,0,4,12,10,9,11,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178842 : Forces 14 118 16 [1,7,6,15,4,12,10,9,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step178843 : Forces 14 118 16 [1,7,6,0,4,12,10,9,11,15,0,3,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step178844 : Forces 14 118 16 [1,7,6,0,4,12,10,9,11,0,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170051 : Forces 14 118 15 [1,7,6,0,4,12,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step178841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178843⟩, step178844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153351 : Forces 14 118 14 [1,7,6,0,4,12,10,9,11,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170051
  decide +kernel

theorem step119027 : Forces 14 118 13 [1,7,6,0,4,12,10,9,11,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153351
  decide +kernel

theorem step178845 : Forces 14 118 16 [1,7,6,0,4,0,10,9,11,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178846 : Forces 14 118 16 [1,7,6,15,4,0,10,9,11,12,0,3,2] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step178847 : Forces 14 118 16 [1,7,6,0,4,15,10,9,11,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step178848 : Forces 14 118 16 [1,7,6,0,4,0,10,9,11,12,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170052 : Forces 14 118 15 [1,7,6,0,4,0,10,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step178845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178846⟩, True.intro⟩, step178847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153352 : Forces 14 118 14 [1,7,6,0,4,0,10,9,11,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170052
  decide +kernel

theorem step119028 : Forces 14 118 13 [1,7,6,0,4,0,10,9,11,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153352
  decide +kernel

theorem step119029 : Forces 14 118 13 [1,7,6,0,4,0,10,9,11,0,12,3,2] [] Required := by
  refine priced 10000 [(769,p 0xd9aa48a520528e44831468a41852082902),(257,p 0x14a50d18c5162906),(2051,p 0x52943463142108)] ?_
  decide +kernel

theorem step72015 : Forces 14 118 12 [1,7,6,0,4,0,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119026⟩, True.intro⟩, step119027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119028⟩, step119029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119030 : Forces 14 118 13 [1,7,6,0,4,0,10,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119031 : Forces 14 118 13 [1,7,6,12,4,0,10,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119032 : Forces 14 118 13 [1,7,6,0,4,12,10,9,0,11,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step178849 : Forces 14 118 16 [1,7,6,0,4,0,10,9,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178850 : Forces 14 118 16 [1,7,6,15,4,0,10,9,12,11,0,3,2] [] Required := by
  refine collision 1 5 7 10 32 ?_
  decide +kernel

theorem step178851 : Forces 14 118 16 [1,7,6,0,4,15,10,9,12,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step178852 : Forces 14 118 16 [1,7,6,0,4,0,10,9,12,11,15,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step170053 : Forces 14 118 15 [1,7,6,0,4,0,10,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step178849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178850⟩, True.intro⟩, step178851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153353 : Forces 14 118 14 [1,7,6,0,4,0,10,9,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170053
  decide +kernel

theorem step119033 : Forces 14 118 13 [1,7,6,0,4,0,10,9,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153353
  decide +kernel

theorem step119034 : Forces 14 118 13 [1,7,6,0,4,0,10,9,0,11,12,3,2] [] Required := by
  refine priced 11 [(1,p 0x6ca4a04a4e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step72016 : Forces 14 118 12 [1,7,6,0,4,0,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119031⟩, True.intro⟩, step119032⟩, True.intro⟩, True.intro⟩, step119033⟩, True.intro⟩, step119034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72017 : Forces 14 118 12 [1,7,6,0,4,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38084 : Forces 14 118 11 [1,7,6,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72013⟩, True.intro⟩, step72014⟩, True.intro⟩, True.intro⟩, step72015⟩, step72016⟩, step72017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72018 : Forces 14 118 12 [1,7,6,0,4,0,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step72019 : Forces 14 118 12 [1,7,6,11,4,0,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step119035 : Forces 14 118 13 [1,7,6,0,4,11,0,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step119036 : Forces 14 118 13 [1,7,6,12,4,11,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step119037 : Forces 14 118 13 [1,7,6,0,4,11,12,9,10,0,0,3,2] [] Required := by
  refine priced 10003 [(690,p 0x6db354914a40a51c78c41862083102),(344,p 0x1b294a162106),(2759,p 0x2e5294)] ?_
  decide +kernel

theorem step119038 : Forces 14 118 13 [1,7,6,0,4,11,0,9,10,12,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a92730939478c41862083102),(769,p 0xb5ac39ce),(770,p 0x39ce)] ?_
  decide +kernel

theorem step119039 : Forces 14 118 13 [1,7,6,0,4,11,0,9,10,0,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step72020 : Forces 14 118 12 [1,7,6,0,4,11,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119036⟩, True.intro⟩, True.intro⟩, step119037⟩, True.intro⟩, True.intro⟩, step119038⟩, step119039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119040 : Forces 14 118 13 [1,7,6,0,4,0,11,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119041 : Forces 14 118 13 [1,7,6,12,4,0,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step178853 : Forces 14 118 16 [1,7,6,0,4,12,11,9,10,0,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step178854 : Forces 14 118 16 [1,7,6,15,4,12,11,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185940 : Forces 14 118 18 [1,7,6,0,4,12,11,9,10,15,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185941 : Forces 14 118 18 [1,7,6,17,4,12,11,9,10,15,0,3,2] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step185942 : Forces 14 118 18 [1,7,6,0,4,12,11,9,10,15,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step183916 : Forces 14 118 17 [1,7,6,0,4,12,11,9,10,15,0,3,2] [] Required := by
  refine splitGap ?_ step185940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178855 : Forces 14 118 16 [1,7,6,0,4,12,11,9,10,15,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183916
  decide +kernel

theorem step178856 : Forces 14 118 16 [1,7,6,0,4,12,11,9,10,0,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170054 : Forces 14 118 15 [1,7,6,0,4,12,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step178853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178855⟩, step178856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153354 : Forces 14 118 14 [1,7,6,0,4,12,11,9,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170054
  decide +kernel

theorem step119042 : Forces 14 118 13 [1,7,6,0,4,12,11,9,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153354
  decide +kernel

theorem step178857 : Forces 14 118 16 [1,7,6,0,4,0,11,9,10,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178858 : Forces 14 118 16 [1,7,6,15,4,0,11,9,10,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178859 : Forces 14 118 16 [1,7,6,0,4,15,11,9,10,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step178860 : Forces 14 118 16 [1,7,6,0,4,0,11,9,10,12,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170055 : Forces 14 118 15 [1,7,6,0,4,0,11,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step178857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178858⟩, True.intro⟩, step178859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153355 : Forces 14 118 14 [1,7,6,0,4,0,11,9,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170055
  decide +kernel

theorem step119043 : Forces 14 118 13 [1,7,6,0,4,0,11,9,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153355
  decide +kernel

theorem step119044 : Forces 14 118 13 [1,7,6,0,4,0,11,9,10,0,12,3,2] [] Required := by
  refine priced 10000 [(769,p 0xd9aa48a520528e44831468a41852082902),(257,p 0x14a50d18c5162906),(2051,p 0x52943463142108)] ?_
  decide +kernel

theorem step72021 : Forces 14 118 12 [1,7,6,0,4,0,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119041⟩, True.intro⟩, step119042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119043⟩, step119044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119045 : Forces 14 118 13 [1,7,6,0,4,0,0,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step119046 : Forces 14 118 13 [1,7,6,12,4,0,0,9,10,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 30 ?_
  decide +kernel

theorem step178861 : Forces 14 118 16 [1,7,6,0,4,12,0,9,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178862 : Forces 14 118 16 [1,7,6,15,4,12,0,9,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step185943 : Forces 14 118 18 [1,7,6,0,4,12,15,9,10,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185944 : Forces 14 118 18 [1,7,6,17,4,12,15,9,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185945 : Forces 14 118 18 [1,7,6,0,4,12,15,9,10,11,17,3,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step183917 : Forces 14 118 17 [1,7,6,0,4,12,15,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step185943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178863 : Forces 14 118 16 [1,7,6,0,4,12,15,9,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183917
  decide +kernel

theorem step178864 : Forces 14 118 16 [1,7,6,0,4,12,0,9,10,11,15,3,2] [] Required := by
  refine priced 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] ?_
  decide +kernel

theorem step170056 : Forces 14 118 15 [1,7,6,0,4,12,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step178861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178862⟩, True.intro⟩, True.intro⟩, step178863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153356 : Forces 14 118 14 [1,7,6,0,4,12,0,9,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170056
  decide +kernel

theorem step119047 : Forces 14 118 13 [1,7,6,0,4,12,0,9,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153356
  decide +kernel

theorem step119048 : Forces 14 118 13 [1,7,6,0,4,0,12,9,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119049 : Forces 14 118 13 [1,7,6,0,4,0,0,9,10,11,12,3,2] [] Required := by
  refine priced 9998 [(545,p 0x154c931478c41852082902),(364,p 0x1344831468a41852082902),(303,p 0x113c73142908),(121,p 0x113463142108)] ?_
  decide +kernel

theorem step72022 : Forces 14 118 12 [1,7,6,0,4,0,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119046⟩, True.intro⟩, step119047⟩, step119048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72023 : Forces 14 118 12 [1,7,6,0,4,0,0,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38085 : Forces 14 118 11 [1,7,6,0,4,0,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72019⟩, True.intro⟩, step72020⟩, step72021⟩, True.intro⟩, True.intro⟩, step72022⟩, step72023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72024 : Forces 14 118 12 [1,7,6,0,4,0,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72025 : Forces 14 118 12 [1,7,6,11,4,0,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step72026 : Forces 14 118 12 [1,7,6,0,4,11,0,9,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad45ca4a0990730839468c41852082902),(3,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step119050 : Forces 14 118 13 [1,7,6,0,4,0,11,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119051 : Forces 14 118 13 [1,7,6,12,4,0,11,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119052 : Forces 14 118 13 [1,7,6,0,4,12,11,9,0,10,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x6cd5a8a94940949c68a41852082902),(3333,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step178865 : Forces 14 118 16 [1,7,6,0,4,0,11,9,12,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178866 : Forces 14 118 16 [1,7,6,15,4,0,11,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step183918 : Forces 14 118 17 [1,7,6,0,4,15,11,9,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183919 : Forces 14 118 17 [1,7,6,16,4,15,11,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step183920 : Forces 14 118 17 [1,7,6,0,4,15,11,9,12,10,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178867 : Forces 14 118 16 [1,7,6,0,4,15,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step183918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178868 : Forces 14 118 16 [1,7,6,0,4,0,11,9,12,10,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170057 : Forces 14 118 15 [1,7,6,0,4,0,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step178865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178866⟩, True.intro⟩, step178867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153357 : Forces 14 118 14 [1,7,6,0,4,0,11,9,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170057
  decide +kernel

theorem step119053 : Forces 14 118 13 [1,7,6,0,4,0,11,9,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153357
  decide +kernel

theorem step119054 : Forces 14 118 13 [1,7,6,0,4,0,11,9,0,10,12,3,2] [] Required := by
  refine priced 11 [(1,p 0x6ca4a04a4e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step72027 : Forces 14 118 12 [1,7,6,0,4,0,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119051⟩, True.intro⟩, step119052⟩, True.intro⟩, True.intro⟩, step119053⟩, True.intro⟩, step119054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119055 : Forces 14 118 13 [1,7,6,0,4,0,0,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step119056 : Forces 14 118 13 [1,7,6,12,4,0,0,9,11,10,0,3,2] [] Required := by
  refine collision 0 5 7 10 30 ?_
  decide +kernel

theorem step178869 : Forces 14 118 16 [1,7,6,0,4,12,0,9,11,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178870 : Forces 14 118 16 [1,7,6,15,4,12,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step185946 : Forces 14 118 18 [1,7,6,0,4,12,15,9,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185947 : Forces 14 118 18 [1,7,6,17,4,12,15,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185948 : Forces 14 118 18 [1,7,6,0,4,12,15,9,11,10,17,3,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step183921 : Forces 14 118 17 [1,7,6,0,4,12,15,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step185946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178871 : Forces 14 118 16 [1,7,6,0,4,12,15,9,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183921
  decide +kernel

theorem step178872 : Forces 14 118 16 [1,7,6,0,4,12,0,9,11,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170058 : Forces 14 118 15 [1,7,6,0,4,12,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step178869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178870⟩, True.intro⟩, True.intro⟩, step178871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153358 : Forces 14 118 14 [1,7,6,0,4,12,0,9,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step170058
  decide +kernel

theorem step119057 : Forces 14 118 13 [1,7,6,0,4,12,0,9,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step153358
  decide +kernel

theorem step119058 : Forces 14 118 13 [1,7,6,0,4,0,12,9,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119059 : Forces 14 118 13 [1,7,6,0,4,0,0,9,11,10,12,3,2] [] Required := by
  refine priced 9998 [(545,p 0x154c931478c41852082902),(364,p 0x1344831468a41852082902),(303,p 0x113c73142908),(121,p 0x113463142108)] ?_
  decide +kernel

theorem step72028 : Forces 14 118 12 [1,7,6,0,4,0,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119056⟩, True.intro⟩, step119057⟩, step119058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72029 : Forces 14 118 12 [1,7,6,0,4,0,0,9,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step38086 : Forces 14 118 11 [1,7,6,0,4,0,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72025⟩, True.intro⟩, step72026⟩, step72027⟩, True.intro⟩, step72028⟩, True.intro⟩, step72029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38087 : Forces 14 118 11 [1,7,6,0,4,0,0,9,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step20447 : Forces 14 118 10 [1,7,6,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38082⟩, True.intro⟩, step38083⟩, step38084⟩, True.intro⟩, step38085⟩, step38086⟩, step38087⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

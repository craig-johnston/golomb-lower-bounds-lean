import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32323 : Forces 13 101 9 [1,3,7,0,0,5,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step32324 : Forces 13 101 9 [1,3,7,8,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step68902 : Forces 13 101 10 [1,3,7,0,8,5,0,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step68903 : Forces 13 101 10 [1,3,7,9,8,5,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step68904 : Forces 13 101 10 [1,3,7,0,8,5,9,6,0,0,0,2] [] Required := by
  refine priced 10007 [(385,p 0x32cb26250312714930a49489041882084102),(769,p 0x6554c94a02108),(1538,p 0x195494a42108),(770,p 0xcaa4a52)] ?_
  decide +kernel

theorem step68905 : Forces 13 101 10 [1,3,7,0,8,5,0,6,9,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step289811 : Forces 13 101 13 [1,3,7,0,8,5,0,6,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step289812 : Forces 13 101 13 [1,3,7,12,8,5,0,6,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step289813 : Forces 13 101 13 [1,3,7,0,8,5,12,6,0,9,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a326250292714930949478c41862083102),(2777,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step289814 : Forces 13 101 13 [1,3,7,0,8,5,0,6,12,9,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step289815 : Forces 13 101 13 [1,3,7,0,8,5,0,6,0,9,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step199693 : Forces 13 101 12 [1,3,7,0,8,5,0,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step289811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289812⟩, True.intro⟩, True.intro⟩, step289813⟩, True.intro⟩, step289814⟩, True.intro⟩, step289815⟩, True.intro⟩
  decide +kernel

theorem step125728 : Forces 13 101 11 [1,3,7,0,8,5,0,6,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step199693
  decide +kernel

theorem step68906 : Forces 13 101 10 [1,3,7,0,8,5,0,6,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step125728
  decide +kernel

theorem step68907 : Forces 13 101 10 [1,3,7,0,8,5,0,6,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32325 : Forces 13 101 9 [1,3,7,0,8,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step68902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68903⟩, True.intro⟩, True.intro⟩, step68904⟩, True.intro⟩, step68905⟩, step68906⟩, step68907⟩, True.intro⟩
  decide +kernel

theorem step32326 : Forces 13 101 9 [1,3,7,0,0,5,8,6,0,0,0,2] [] Required := by
  refine priced 10004 [(181,p 0x65964c4a0524e29262688e41872083902),(1024,p 0x6595494a04a4e25261e58841842082102),(843,p 0x195d525281a2108),(964,p 0x19294a162108)] ?_
  decide +kernel

theorem step68908 : Forces 13 101 10 [1,3,7,0,0,5,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step68909 : Forces 13 101 10 [1,3,7,9,0,5,0,6,8,0,0,2] [] Required := by
  refine priced 9998 [(370,p 0x32c98a48b520992731118a40c51862883142),(1111,p 0xcb2529229482641cc3462902946),(1482,p 0x64a52839ce)] ?_
  decide +kernel

theorem step68910 : Forces 13 101 10 [1,3,7,0,9,5,0,6,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step68911 : Forces 13 101 10 [1,3,7,0,0,5,9,6,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step68912 : Forces 13 101 10 [1,3,7,0,0,5,0,6,8,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41852082902),(1,p 0xc98b51120e61a48841842082102),(2,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step68913 : Forces 13 101 10 [1,3,7,0,0,5,0,6,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32327 : Forces 13 101 9 [1,3,7,0,0,5,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step68908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68909⟩, step68910⟩, True.intro⟩, step68911⟩, True.intro⟩, True.intro⟩, step68912⟩, step68913⟩, True.intro⟩
  decide +kernel

theorem step68914 : Forces 13 101 10 [1,3,7,0,0,5,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step68915 : Forces 13 101 10 [1,3,7,9,0,5,0,6,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step289816 : Forces 13 101 13 [1,3,7,0,9,5,0,6,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step289817 : Forces 13 101 13 [1,3,7,12,9,5,0,6,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step369370 : Forces 13 101 14 [1,3,7,0,9,5,12,6,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step369371 : Forces 13 101 14 [1,3,7,13,9,5,12,6,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step369372 : Forces 13 101 14 [1,3,7,0,9,5,12,6,13,8,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b48c5a078c41862083102),(2777,p 0xc5ac2108)] ?_
  decide +kernel

theorem step369373 : Forces 13 101 14 [1,3,7,0,9,5,12,6,0,8,13,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step289818 : Forces 13 101 13 [1,3,7,0,9,5,12,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step369370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369372⟩, True.intro⟩, step369373⟩, True.intro⟩
  decide +kernel

theorem step369374 : Forces 13 101 14 [1,3,7,0,9,5,0,6,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step369375 : Forces 13 101 14 [1,3,7,13,9,5,0,6,12,8,0,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step369376 : Forces 13 101 14 [1,3,7,0,9,5,13,6,12,8,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step445941 : Forces 13 101 17 [1,3,7,0,9,5,0,6,12,8,13,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445942 : Forces 13 101 17 [1,3,7,16,9,5,0,6,12,8,13,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step445943 : Forces 13 101 17 [1,3,7,0,9,5,16,6,12,8,13,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step436465 : Forces 13 101 16 [1,3,7,0,9,5,0,6,12,8,13,2] [] Required := by
  refine splitGap ?_ step445941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445942⟩, True.intro⟩, True.intro⟩, step445943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414315 : Forces 13 101 15 [1,3,7,0,9,5,0,6,12,8,13,2] [] Required := by
  refine advance 10 12 ?_ step436465
  decide +kernel

theorem step369377 : Forces 13 101 14 [1,3,7,0,9,5,0,6,12,8,13,2] [] Required := by
  refine advance 4 6 ?_ step414315
  decide +kernel

theorem step289819 : Forces 13 101 13 [1,3,7,0,9,5,0,6,12,8,0,2] [] Required := by
  refine splitGap ?_ step369374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369375⟩, True.intro⟩, True.intro⟩, step369376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369377⟩, True.intro⟩
  decide +kernel

theorem step289820 : Forces 13 101 13 [1,3,7,0,9,5,0,6,0,8,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step199694 : Forces 13 101 12 [1,3,7,0,9,5,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step289816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289817⟩, True.intro⟩, True.intro⟩, step289818⟩, True.intro⟩, step289819⟩, True.intro⟩, step289820⟩, True.intro⟩
  decide +kernel

theorem step125729 : Forces 13 101 11 [1,3,7,0,9,5,0,6,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step199694
  decide +kernel

theorem step68916 : Forces 13 101 10 [1,3,7,0,9,5,0,6,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step125729
  decide +kernel

theorem step68917 : Forces 13 101 10 [1,3,7,0,0,5,9,6,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(1666,p 0x62d625291a2108)] ?_
  decide +kernel

theorem step68918 : Forces 13 101 10 [1,3,7,0,0,5,0,6,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step68919 : Forces 13 101 10 [1,3,7,0,0,5,0,6,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32328 : Forces 13 101 9 [1,3,7,0,0,5,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68915⟩, step68916⟩, True.intro⟩, step68917⟩, True.intro⟩, step68918⟩, True.intro⟩, step68919⟩, True.intro⟩
  decide +kernel

theorem step32329 : Forces 13 101 9 [1,3,7,0,0,5,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14476 : Forces 13 101 8 [1,3,7,0,0,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32324⟩, step32325⟩, True.intro⟩, step32326⟩, True.intro⟩, step32327⟩, step32328⟩, step32329⟩, True.intro⟩
  decide +kernel

theorem step32330 : Forces 13 101 9 [1,3,0,7,0,5,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32331 : Forces 13 101 9 [1,3,8,7,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step32332 : Forces 13 101 9 [1,3,0,7,8,5,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step68920 : Forces 13 101 10 [1,3,0,7,0,5,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step68921 : Forces 13 101 10 [1,3,9,7,0,5,8,6,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 19 ?_
  decide +kernel

theorem step68922 : Forces 13 101 10 [1,3,0,7,9,5,8,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68923 : Forces 13 101 10 [1,3,0,7,0,5,8,6,9,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step125730 : Forces 13 101 11 [1,3,0,7,0,5,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125731 : Forces 13 101 11 [1,3,10,7,0,5,8,6,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step125732 : Forces 13 101 11 [1,3,0,7,10,5,8,6,0,9,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step125733 : Forces 13 101 11 [1,3,0,7,0,5,8,6,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step125734 : Forces 13 101 11 [1,3,0,7,0,5,8,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step68924 : Forces 13 101 10 [1,3,0,7,0,5,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step125730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125731⟩, True.intro⟩, step125732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125733⟩, True.intro⟩, step125734⟩, True.intro⟩
  decide +kernel

theorem step125735 : Forces 13 101 11 [1,3,0,7,0,5,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step125736 : Forces 13 101 11 [1,3,10,7,0,5,8,6,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step125737 : Forces 13 101 11 [1,3,0,7,10,5,8,6,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step289821 : Forces 13 101 13 [1,3,0,7,0,5,8,6,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289822 : Forces 13 101 13 [1,3,12,7,0,5,8,6,10,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289823 : Forces 13 101 13 [1,3,0,7,12,5,8,6,10,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step289824 : Forces 13 101 13 [1,3,0,7,0,5,8,6,10,12,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step199695 : Forces 13 101 12 [1,3,0,7,0,5,8,6,10,0,9,2] [] Required := by
  refine splitGap ?_ step289821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289822⟩, True.intro⟩, step289823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125738 : Forces 13 101 11 [1,3,0,7,0,5,8,6,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199695
  decide +kernel

theorem step125739 : Forces 13 101 11 [1,3,0,7,0,5,8,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step68925 : Forces 13 101 10 [1,3,0,7,0,5,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step125735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125736⟩, True.intro⟩, step125737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125738⟩, step125739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32333 : Forces 13 101 9 [1,3,0,7,0,5,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step68920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68921⟩, True.intro⟩, step68922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68923⟩, step68924⟩, step68925⟩, True.intro⟩
  decide +kernel

theorem step68926 : Forces 13 101 10 [1,3,0,7,0,5,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68927 : Forces 13 101 10 [1,3,9,7,0,5,0,6,8,0,0,2] [] Required := by
  refine priced 9998 [(370,p 0x32c98a48b520992731118a40c51862883142),(1111,p 0xcb2529229482641cc3462902946),(1482,p 0x64a52839ce)] ?_
  decide +kernel

theorem step68928 : Forces 13 101 10 [1,3,0,7,9,5,0,6,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step68929 : Forces 13 101 10 [1,3,0,7,0,5,9,6,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step125740 : Forces 13 101 11 [1,3,0,7,0,5,0,6,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125741 : Forces 13 101 11 [1,3,10,7,0,5,0,6,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step125742 : Forces 13 101 11 [1,3,0,7,10,5,0,6,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125743 : Forces 13 101 11 [1,3,0,7,0,5,10,6,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step199696 : Forces 13 101 12 [1,3,0,7,0,5,0,6,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199697 : Forces 13 101 12 [1,3,11,7,0,5,0,6,8,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step199698 : Forces 13 101 12 [1,3,0,7,11,5,0,6,8,9,10,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step199699 : Forces 13 101 12 [1,3,0,7,0,5,11,6,8,9,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step125744 : Forces 13 101 11 [1,3,0,7,0,5,0,6,8,9,10,2] [] Required := by
  refine splitGap ?_ step199696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199697⟩, True.intro⟩, step199698⟩, True.intro⟩, step199699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68930 : Forces 13 101 10 [1,3,0,7,0,5,0,6,8,9,0,2] [] Required := by
  refine splitGap ?_ step125740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125741⟩, True.intro⟩, step125742⟩, True.intro⟩, step125743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125744⟩, True.intro⟩
  decide +kernel

theorem step125745 : Forces 13 101 11 [1,3,0,7,0,5,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125746 : Forces 13 101 11 [1,3,10,7,0,5,0,6,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step125747 : Forces 13 101 11 [1,3,0,7,10,5,0,6,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step289825 : Forces 13 101 13 [1,3,0,7,0,5,10,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289826 : Forces 13 101 13 [1,3,12,7,0,5,10,6,8,0,9,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step289827 : Forces 13 101 13 [1,3,0,7,12,5,10,6,8,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step289828 : Forces 13 101 13 [1,3,0,7,0,5,10,6,8,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step199700 : Forces 13 101 12 [1,3,0,7,0,5,10,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step289825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289826⟩, True.intro⟩, step289827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125748 : Forces 13 101 11 [1,3,0,7,0,5,10,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199700
  decide +kernel

theorem step289829 : Forces 13 101 13 [1,3,0,7,0,5,0,6,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289830 : Forces 13 101 13 [1,3,12,7,0,5,0,6,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step289831 : Forces 13 101 13 [1,3,0,7,12,5,0,6,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step289832 : Forces 13 101 13 [1,3,0,7,0,5,12,6,8,10,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199701 : Forces 13 101 12 [1,3,0,7,0,5,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step289829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289830⟩, True.intro⟩, step289831⟩, True.intro⟩, step289832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125749 : Forces 13 101 11 [1,3,0,7,0,5,0,6,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199701
  decide +kernel

theorem step68931 : Forces 13 101 10 [1,3,0,7,0,5,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step125745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125746⟩, True.intro⟩, step125747⟩, True.intro⟩, step125748⟩, True.intro⟩, True.intro⟩, step125749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32334 : Forces 13 101 9 [1,3,0,7,0,5,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step68926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68927⟩, True.intro⟩, step68928⟩, True.intro⟩, step68929⟩, True.intro⟩, True.intro⟩, step68930⟩, step68931⟩, True.intro⟩
  decide +kernel

theorem step68932 : Forces 13 101 10 [1,3,0,7,0,5,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68933 : Forces 13 101 10 [1,3,9,7,0,5,0,6,0,8,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step68934 : Forces 13 101 10 [1,3,0,7,9,5,0,6,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step125750 : Forces 13 101 11 [1,3,0,7,0,5,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125751 : Forces 13 101 11 [1,3,10,7,0,5,9,6,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step125752 : Forces 13 101 11 [1,3,0,7,10,5,9,6,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125753 : Forces 13 101 11 [1,3,0,7,0,5,9,6,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step125754 : Forces 13 101 11 [1,3,0,7,0,5,9,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step68935 : Forces 13 101 10 [1,3,0,7,0,5,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step125750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125751⟩, True.intro⟩, step125752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125753⟩, True.intro⟩, step125754⟩, True.intro⟩
  decide +kernel

theorem step125755 : Forces 13 101 11 [1,3,0,7,0,5,0,6,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125756 : Forces 13 101 11 [1,3,10,7,0,5,0,6,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step125757 : Forces 13 101 11 [1,3,0,7,10,5,0,6,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125758 : Forces 13 101 11 [1,3,0,7,0,5,10,6,9,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step199702 : Forces 13 101 12 [1,3,0,7,0,5,0,6,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199703 : Forces 13 101 12 [1,3,11,7,0,5,0,6,9,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step199704 : Forces 13 101 12 [1,3,0,7,11,5,0,6,9,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step199705 : Forces 13 101 12 [1,3,0,7,0,5,11,6,9,8,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step125759 : Forces 13 101 11 [1,3,0,7,0,5,0,6,9,8,10,2] [] Required := by
  refine splitGap ?_ step199702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199703⟩, True.intro⟩, step199704⟩, True.intro⟩, step199705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68936 : Forces 13 101 10 [1,3,0,7,0,5,0,6,9,8,0,2] [] Required := by
  refine splitGap ?_ step125755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125756⟩, True.intro⟩, step125757⟩, True.intro⟩, step125758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125759⟩, True.intro⟩
  decide +kernel

theorem step125760 : Forces 13 101 11 [1,3,0,7,0,5,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125761 : Forces 13 101 11 [1,3,10,7,0,5,0,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step125762 : Forces 13 101 11 [1,3,0,7,10,5,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step289833 : Forces 13 101 13 [1,3,0,7,0,5,10,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289834 : Forces 13 101 13 [1,3,12,7,0,5,10,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step289835 : Forces 13 101 13 [1,3,0,7,12,5,10,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step289836 : Forces 13 101 13 [1,3,0,7,0,5,10,6,12,8,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step199706 : Forces 13 101 12 [1,3,0,7,0,5,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step289833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289834⟩, True.intro⟩, step289835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125763 : Forces 13 101 11 [1,3,0,7,0,5,10,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199706
  decide +kernel

theorem step289837 : Forces 13 101 13 [1,3,0,7,0,5,0,6,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289838 : Forces 13 101 13 [1,3,12,7,0,5,0,6,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step289839 : Forces 13 101 13 [1,3,0,7,12,5,0,6,10,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step289840 : Forces 13 101 13 [1,3,0,7,0,5,12,6,10,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step199707 : Forces 13 101 12 [1,3,0,7,0,5,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step289837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289838⟩, True.intro⟩, step289839⟩, True.intro⟩, step289840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125764 : Forces 13 101 11 [1,3,0,7,0,5,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199707
  decide +kernel

theorem step68937 : Forces 13 101 10 [1,3,0,7,0,5,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step125760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125761⟩, True.intro⟩, step125762⟩, True.intro⟩, step125763⟩, True.intro⟩, step125764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32335 : Forces 13 101 9 [1,3,0,7,0,5,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68933⟩, True.intro⟩, step68934⟩, True.intro⟩, step68935⟩, True.intro⟩, step68936⟩, True.intro⟩, step68937⟩, True.intro⟩
  decide +kernel

theorem step68938 : Forces 13 101 10 [1,3,0,7,0,5,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68939 : Forces 13 101 10 [1,3,9,7,0,5,0,6,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step199708 : Forces 13 101 12 [1,3,0,7,9,5,0,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199709 : Forces 13 101 12 [1,3,11,7,9,5,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199710 : Forces 13 101 12 [1,3,0,7,9,5,11,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step199711 : Forces 13 101 12 [1,3,0,7,9,5,0,6,11,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step199712 : Forces 13 101 12 [1,3,0,7,9,5,0,6,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step125765 : Forces 13 101 11 [1,3,0,7,9,5,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step199708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199710⟩, True.intro⟩, step199711⟩, step199712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68940 : Forces 13 101 10 [1,3,0,7,9,5,0,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125765
  decide +kernel

theorem step199713 : Forces 13 101 12 [1,3,0,7,0,5,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199714 : Forces 13 101 12 [1,3,11,7,0,5,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step289841 : Forces 13 101 13 [1,3,0,7,11,5,9,6,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289842 : Forces 13 101 13 [1,3,12,7,11,5,9,6,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step289843 : Forces 13 101 13 [1,3,0,7,11,5,9,6,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step289844 : Forces 13 101 13 [1,3,0,7,11,5,9,6,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step199715 : Forces 13 101 12 [1,3,0,7,11,5,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step289841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289843⟩, step289844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289845 : Forces 13 101 13 [1,3,0,7,0,5,9,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289846 : Forces 13 101 13 [1,3,12,7,0,5,9,6,11,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step289847 : Forces 13 101 13 [1,3,0,7,12,5,9,6,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step289848 : Forces 13 101 13 [1,3,0,7,0,5,9,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step199716 : Forces 13 101 12 [1,3,0,7,0,5,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step289845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289846⟩, True.intro⟩, step289847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289849 : Forces 13 101 13 [1,3,0,7,0,5,9,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289850 : Forces 13 101 13 [1,3,12,7,0,5,9,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step289851 : Forces 13 101 13 [1,3,0,7,12,5,9,6,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step369378 : Forces 13 101 14 [1,3,0,7,0,5,9,6,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369379 : Forces 13 101 14 [1,3,13,7,0,5,9,6,12,11,8,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step369380 : Forces 13 101 14 [1,3,0,7,13,5,9,6,12,11,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step289852 : Forces 13 101 13 [1,3,0,7,0,5,9,6,12,11,8,2] [] Required := by
  refine splitGap ?_ step369378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369379⟩, True.intro⟩, step369380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199717 : Forces 13 101 12 [1,3,0,7,0,5,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step289849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289850⟩, True.intro⟩, step289851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125766 : Forces 13 101 11 [1,3,0,7,0,5,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step199713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199714⟩, True.intro⟩, step199715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199716⟩, step199717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68941 : Forces 13 101 10 [1,3,0,7,0,5,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125766
  decide +kernel

theorem step199718 : Forces 13 101 12 [1,3,0,7,0,5,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199719 : Forces 13 101 12 [1,3,11,7,0,5,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step289853 : Forces 13 101 13 [1,3,0,7,11,5,0,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289854 : Forces 13 101 13 [1,3,12,7,11,5,0,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step289855 : Forces 13 101 13 [1,3,0,7,11,5,12,6,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step369381 : Forces 13 101 14 [1,3,0,7,11,5,0,6,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369382 : Forces 13 101 14 [1,3,13,7,11,5,0,6,9,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step369383 : Forces 13 101 14 [1,3,0,7,11,5,13,6,9,12,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step289856 : Forces 13 101 13 [1,3,0,7,11,5,0,6,9,12,8,2] [] Required := by
  refine splitGap ?_ step369381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199720 : Forces 13 101 12 [1,3,0,7,11,5,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step289853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289855⟩, True.intro⟩, True.intro⟩, step289856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289857 : Forces 13 101 13 [1,3,0,7,0,5,11,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289858 : Forces 13 101 13 [1,3,12,7,0,5,11,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step289859 : Forces 13 101 13 [1,3,0,7,12,5,11,6,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step289860 : Forces 13 101 13 [1,3,0,7,0,5,11,6,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step199721 : Forces 13 101 12 [1,3,0,7,0,5,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step289857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289858⟩, True.intro⟩, step289859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289861 : Forces 13 101 13 [1,3,0,7,0,5,0,6,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289862 : Forces 13 101 13 [1,3,12,7,0,5,0,6,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step289863 : Forces 13 101 13 [1,3,0,7,12,5,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step289864 : Forces 13 101 13 [1,3,0,7,0,5,12,6,9,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step199722 : Forces 13 101 12 [1,3,0,7,0,5,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step289861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289862⟩, True.intro⟩, step289863⟩, True.intro⟩, step289864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125767 : Forces 13 101 11 [1,3,0,7,0,5,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step199718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199719⟩, True.intro⟩, step199720⟩, True.intro⟩, step199721⟩, True.intro⟩, True.intro⟩, step199722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68942 : Forces 13 101 10 [1,3,0,7,0,5,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125767
  decide +kernel

theorem step199723 : Forces 13 101 12 [1,3,0,7,0,5,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199724 : Forces 13 101 12 [1,3,11,7,0,5,0,6,0,9,8,2] [] Required := by
  refine priced 10 [(1,p 0xc94941120e61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step289865 : Forces 13 101 13 [1,3,0,7,11,5,0,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289866 : Forces 13 101 13 [1,3,12,7,11,5,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step289867 : Forces 13 101 13 [1,3,0,7,11,5,12,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step289868 : Forces 13 101 13 [1,3,0,7,11,5,0,6,12,9,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step199725 : Forces 13 101 12 [1,3,0,7,11,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step289865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289867⟩, True.intro⟩, step289868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199726 : Forces 13 101 12 [1,3,0,7,0,5,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step199727 : Forces 13 101 12 [1,3,0,7,0,5,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125768 : Forces 13 101 11 [1,3,0,7,0,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step199723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199724⟩, True.intro⟩, step199725⟩, True.intro⟩, step199726⟩, True.intro⟩, step199727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68943 : Forces 13 101 10 [1,3,0,7,0,5,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125768
  decide +kernel

theorem step32336 : Forces 13 101 9 [1,3,0,7,0,5,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step68938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68939⟩, True.intro⟩, step68940⟩, True.intro⟩, step68941⟩, True.intro⟩, step68942⟩, step68943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14477 : Forces 13 101 8 [1,3,0,7,0,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32331⟩, True.intro⟩, step32332⟩, True.intro⟩, step32333⟩, True.intro⟩, step32334⟩, step32335⟩, step32336⟩, True.intro⟩
  decide +kernel

end Pure13L101

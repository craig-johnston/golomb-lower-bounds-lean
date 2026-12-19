import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8383 : Forces 13 101 7 [1,0,0,0,4,0,5,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step40289 : Forces 13 101 9 [1,6,0,0,4,0,5,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83748 : Forces 13 101 10 [1,6,8,0,4,0,5,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83749 : Forces 13 101 10 [1,6,8,9,4,0,5,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83750 : Forces 13 101 10 [1,6,8,0,4,9,5,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step83751 : Forces 13 101 10 [1,6,8,0,4,0,5,9,3,0,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step83752 : Forces 13 101 10 [1,6,8,0,4,0,5,0,3,9,0,2] [] Required := by
  refine priced 10003 [(667,p 0x3262d431692a520e4c831478a41852082902),(333,p 0xc98b50c5a4992838f1cc5162906),(667,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step144740 : Forces 13 101 11 [1,6,8,0,4,0,5,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144741 : Forces 13 101 11 [1,6,8,10,4,0,5,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step144742 : Forces 13 101 11 [1,6,8,0,4,10,5,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step144743 : Forces 13 101 11 [1,6,8,0,4,0,5,10,3,0,9,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step144744 : Forces 13 101 11 [1,6,8,0,4,0,5,0,3,10,9,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step83753 : Forces 13 101 10 [1,6,8,0,4,0,5,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144741⟩, True.intro⟩, step144742⟩, True.intro⟩, step144743⟩, True.intro⟩, step144744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40290 : Forces 13 101 9 [1,6,8,0,4,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83749⟩, True.intro⟩, step83750⟩, True.intro⟩, step83751⟩, True.intro⟩, step83752⟩, step83753⟩, True.intro⟩
  decide +kernel

theorem step40291 : Forces 13 101 9 [1,6,0,8,4,0,5,0,3,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314932520e4c9314398834518828c2),(1,p 0x65931492a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step83754 : Forces 13 101 10 [1,6,0,0,4,8,5,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83755 : Forces 13 101 10 [1,6,9,0,4,8,5,0,3,0,0,2] [] Required := by
  refine priced 10006 [(556,p 0x32c98a499290712830941478e41862083102),(555,p 0xcaa52924c841c2108),(1667,p 0x32a94a4884202108),(555,p 0x62d6)] ?_
  decide +kernel

theorem step83756 : Forces 13 101 10 [1,6,0,9,4,8,5,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step83757 : Forces 13 101 10 [1,6,0,0,4,8,5,9,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83758 : Forces 13 101 10 [1,6,0,0,4,8,5,0,3,9,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step144745 : Forces 13 101 11 [1,6,0,0,4,8,5,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144746 : Forces 13 101 11 [1,6,10,0,4,8,5,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step144747 : Forces 13 101 11 [1,6,0,10,4,8,5,0,3,0,9,2] [] Required := by
  refine priced 10002 [(278,p 0xc98a499310714830a4144a083c718838c2),(833,p 0x32629254941c420c2c418820c2),(139,p 0x2a5292)] ?_
  decide +kernel

theorem step144748 : Forces 13 101 11 [1,6,0,0,4,8,5,10,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144749 : Forces 13 101 11 [1,6,0,0,4,8,5,0,3,10,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step83759 : Forces 13 101 10 [1,6,0,0,4,8,5,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144746⟩, step144747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144748⟩, True.intro⟩, step144749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40292 : Forces 13 101 9 [1,6,0,0,4,8,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83755⟩, step83756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83757⟩, True.intro⟩, step83758⟩, step83759⟩, True.intro⟩
  decide +kernel

theorem step40293 : Forces 13 101 9 [1,6,0,0,4,0,5,8,3,0,0,2] [] Required := by
  refine priced 10001 [(130,p 0x659314918a40a51c992628f34518828c2),(779,p 0x659314918a40a51c992628d2c518828c2),(130,p 0x32c98a48a520992628d2c518828c2),(130,p 0xc5ac78c628b24318818c2)] ?_
  decide +kernel

theorem step40294 : Forces 13 101 9 [1,6,0,0,4,0,5,0,3,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c990628f2c518828c2),(555,p 0x64c5a862d254941c78e628d2c318818c2),(556,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step83760 : Forces 13 101 10 [1,6,0,0,4,0,5,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223196 : Forces 13 101 12 [1,6,9,0,4,0,5,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223197 : Forces 13 101 12 [1,6,9,11,4,0,5,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step223198 : Forces 13 101 12 [1,6,9,0,4,11,5,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step223199 : Forces 13 101 12 [1,6,9,0,4,0,5,11,3,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step223200 : Forces 13 101 12 [1,6,9,0,4,0,5,0,3,11,8,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step144750 : Forces 13 101 11 [1,6,9,0,4,0,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223197⟩, True.intro⟩, step223198⟩, True.intro⟩, step223199⟩, True.intro⟩, step223200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83761 : Forces 13 101 10 [1,6,9,0,4,0,5,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144750
  decide +kernel

theorem step223201 : Forces 13 101 12 [1,6,0,9,4,0,5,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223202 : Forces 13 101 12 [1,6,11,9,4,0,5,0,3,0,8,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step223203 : Forces 13 101 12 [1,6,0,9,4,11,5,0,3,0,8,2] [] Required := by
  refine priced 9998 [(208,p 0xc98a499310714830a4144a083c718838c2),(417,p 0x64c524a948389418420a2c518828c2),(625,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step223204 : Forces 13 101 12 [1,6,0,9,4,0,5,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step316682 : Forces 13 101 13 [1,6,0,9,4,0,5,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316683 : Forces 13 101 13 [1,6,12,9,4,0,5,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316684 : Forces 13 101 13 [1,6,0,9,4,12,5,0,3,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step316685 : Forces 13 101 13 [1,6,0,9,4,0,5,12,3,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step223205 : Forces 13 101 12 [1,6,0,9,4,0,5,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step316682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316683⟩, True.intro⟩, True.intro⟩, step316684⟩, True.intro⟩, step316685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144751 : Forces 13 101 11 [1,6,0,9,4,0,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223202⟩, True.intro⟩, True.intro⟩, step223203⟩, True.intro⟩, step223204⟩, True.intro⟩, step223205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83762 : Forces 13 101 10 [1,6,0,9,4,0,5,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144751
  decide +kernel

theorem step223206 : Forces 13 101 12 [1,6,0,0,4,9,5,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223207 : Forces 13 101 12 [1,6,11,0,4,9,5,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step223208 : Forces 13 101 12 [1,6,0,11,4,9,5,0,3,0,8,2] [] Required := by
  refine priced 9998 [(208,p 0xc98a499310714830a4144a083c718838c2),(417,p 0x64c524a948389418420a2c518828c2),(625,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step223209 : Forces 13 101 12 [1,6,0,0,4,9,5,11,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223210 : Forces 13 101 12 [1,6,0,0,4,9,5,0,3,11,8,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144752 : Forces 13 101 11 [1,6,0,0,4,9,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223207⟩, step223208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223209⟩, True.intro⟩, step223210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83763 : Forces 13 101 10 [1,6,0,0,4,9,5,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144752
  decide +kernel

theorem step83764 : Forces 13 101 10 [1,6,0,0,4,0,5,9,3,0,8,2] [] Required := by
  refine priced 10001 [(405,p 0x19314918a40c51ca92628f34518828c2),(136,p 0x19314918a40a51c992628f34518828c2),(270,p 0xc98a48c520990628f2c518828c2),(135,p 0xc98a48a520990628f2c518828c2)] ?_
  decide +kernel

theorem step83765 : Forces 13 101 10 [1,6,0,0,4,0,5,0,3,9,8,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step40295 : Forces 13 101 9 [1,6,0,0,4,0,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83761⟩, step83762⟩, True.intro⟩, step83763⟩, True.intro⟩, step83764⟩, True.intro⟩, step83765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18183 : Forces 13 101 8 [1,6,0,0,4,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40290⟩, step40291⟩, True.intro⟩, step40292⟩, True.intro⟩, step40293⟩, True.intro⟩, step40294⟩, step40295⟩, True.intro⟩
  decide +kernel

theorem step8384 : Forces 13 101 7 [1,6,0,0,4,0,5,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18183
  decide +kernel

theorem step18184 : Forces 13 101 8 [1,0,6,0,4,0,5,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step83766 : Forces 13 101 10 [1,7,6,0,4,0,5,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83767 : Forces 13 101 10 [1,7,6,9,4,0,5,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step83768 : Forces 13 101 10 [1,7,6,0,4,9,5,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step83769 : Forces 13 101 10 [1,7,6,0,4,0,5,9,3,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step83770 : Forces 13 101 10 [1,7,6,0,4,0,5,0,3,9,0,2] [] Required := by
  refine priced 10003 [(25,p 0x3262d4316932520e4c931478e41862083102),(343,p 0x3262d4316932520e4c931478c41852082902),(294,p 0x3262d431692a520e44731478c41852082902),(882,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step144753 : Forces 13 101 11 [1,7,6,0,4,0,5,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144754 : Forces 13 101 11 [1,7,6,10,4,0,5,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step144755 : Forces 13 101 11 [1,7,6,0,4,10,5,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step144756 : Forces 13 101 11 [1,7,6,0,4,0,5,10,3,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144757 : Forces 13 101 11 [1,7,6,0,4,0,5,0,3,10,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83771 : Forces 13 101 10 [1,7,6,0,4,0,5,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144754⟩, True.intro⟩, step144755⟩, True.intro⟩, step144756⟩, True.intro⟩, step144757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40296 : Forces 13 101 9 [1,7,6,0,4,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83767⟩, True.intro⟩, step83768⟩, True.intro⟩, step83769⟩, True.intro⟩, step83770⟩, step83771⟩, True.intro⟩
  decide +kernel

theorem step18185 : Forces 13 101 8 [1,7,6,0,4,0,5,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40296
  decide +kernel

theorem step18186 : Forces 13 101 8 [1,0,6,7,4,0,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step18187 : Forces 13 101 8 [1,0,6,0,4,7,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18188 : Forces 13 101 8 [1,0,6,0,4,0,5,7,3,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step18189 : Forces 13 101 8 [1,0,6,0,4,0,5,0,3,7,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step40297 : Forces 13 101 9 [1,0,6,0,4,0,5,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step40298 : Forces 13 101 9 [1,8,6,0,4,0,5,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40299 : Forces 13 101 9 [1,0,6,8,4,0,5,0,3,0,7,2] [] Required := by
  refine priced 10000 [(222,p 0x19314932620e54931449881cc3162882),(445,p 0x19314932520e4c7314398818c3162882),(444,p 0xc98a49325071e398a1cc4122082)] ?_
  decide +kernel

theorem step40300 : Forces 13 101 9 [1,0,6,0,4,8,5,0,3,0,7,2] [] Required := by
  refine priced 10000 [(312,p 0x19314932520e250612828f1c831a3082),(313,p 0x19314932520e250612828f1c83162882),(625,p 0x64c524992838b10830e1882),(938,p 0xa1082)] ?_
  decide +kernel

theorem step40301 : Forces 13 101 9 [1,0,6,0,4,0,5,8,3,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c992628d1883162882),(2,p 0xc98a48c520990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step40302 : Forces 13 101 9 [1,0,6,0,4,0,5,0,3,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step18190 : Forces 13 101 8 [1,0,6,0,4,0,5,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40298⟩, True.intro⟩, step40299⟩, True.intro⟩, step40300⟩, True.intro⟩, step40301⟩, True.intro⟩, step40302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8385 : Forces 13 101 7 [1,0,6,0,4,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18185⟩, True.intro⟩, step18186⟩, True.intro⟩, step18187⟩, True.intro⟩, step18188⟩, True.intro⟩, step18189⟩, step18190⟩, True.intro⟩
  decide +kernel

theorem step8386 : Forces 13 101 7 [1,0,0,6,4,0,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8387 : Forces 13 101 7 [1,0,0,0,4,6,5,0,3,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8388 : Forces 13 101 7 [1,0,0,0,4,0,5,6,3,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8389 : Forces 13 101 7 [1,0,0,0,4,0,5,0,3,6,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step18191 : Forces 13 101 8 [1,0,0,0,4,0,5,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step18192 : Forces 13 101 8 [1,7,0,0,4,0,5,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step83772 : Forces 13 101 10 [1,0,7,0,4,0,5,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223211 : Forces 13 101 12 [1,9,7,0,4,0,5,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223212 : Forces 13 101 12 [1,9,7,11,4,0,5,0,3,0,6,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step223213 : Forces 13 101 12 [1,9,7,0,4,11,5,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step223214 : Forces 13 101 12 [1,9,7,0,4,0,5,11,3,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step223215 : Forces 13 101 12 [1,9,7,0,4,0,5,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step144758 : Forces 13 101 11 [1,9,7,0,4,0,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step223211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223212⟩, True.intro⟩, step223213⟩, True.intro⟩, step223214⟩, True.intro⟩, step223215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83773 : Forces 13 101 10 [1,9,7,0,4,0,5,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144758
  decide +kernel

theorem step83774 : Forces 13 101 10 [1,0,7,9,4,0,5,0,3,0,6,2] [] Required := by
  refine priced 10000 [(128,p 0x193149324a0e4c931439881cc3162882),(513,p 0xc98a499250726418a1cc4162882),(128,p 0xc98a495250726418a1cc4162882),(128,p 0xc98a495250722398a18c4162882),(129,p 0xc98a49525071e398a18c4162882),(128,p 0xc98a49325071e398a18c4162882),(128,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step83775 : Forces 13 101 10 [1,0,7,0,4,9,5,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e250612828f1c83162882),(1,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step83776 : Forces 13 101 10 [1,0,7,0,4,0,5,9,3,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step83777 : Forces 13 101 10 [1,0,7,0,4,0,5,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40303 : Forces 13 101 9 [1,0,7,0,4,0,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83773⟩, True.intro⟩, step83774⟩, True.intro⟩, step83775⟩, True.intro⟩, step83776⟩, True.intro⟩, step83777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18193 : Forces 13 101 8 [1,0,7,0,4,0,5,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40303
  decide +kernel

theorem step18194 : Forces 13 101 8 [1,0,0,7,4,0,5,0,3,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x32629264c41c99262873107962882),(555,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step18195 : Forces 13 101 8 [1,0,0,0,4,7,5,0,3,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step18196 : Forces 13 101 8 [1,0,0,0,4,0,5,7,3,0,6,2] [] Required := by
  refine priced 10002 [(133,p 0x326292314818a39924c5267962882),(334,p 0x326292314818a39324c51e5962882),(333,p 0x326292314818a39320c51e5922082),(467,p 0x20c61248e1882),(1200,p 0x1238a1082)] ?_
  decide +kernel

theorem step18197 : Forces 13 101 8 [1,0,0,0,4,0,5,0,3,7,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283911cc51e5922082),(454,p 0xa9283911cc51a58e1882),(455,p 0x992838f18c51648e1882),(909,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step8390 : Forces 13 101 7 [1,0,0,0,4,0,5,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18192⟩, step18193⟩, step18194⟩, True.intro⟩, step18195⟩, True.intro⟩, step18196⟩, True.intro⟩, step18197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3213 : Forces 13 101 6 [1,0,0,0,4,0,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8384⟩, step8385⟩, step8386⟩, True.intro⟩, step8387⟩, True.intro⟩, step8388⟩, True.intro⟩, step8389⟩, step8390⟩, True.intro⟩
  decide +kernel

theorem step3214 : Forces 13 101 6 [1,0,0,0,4,0,0,5,3,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step3215 : Forces 13 101 6 [1,0,0,0,4,0,0,0,3,5,0,2] [] Required := by
  refine priced 10006 [(53,p 0x19316a18b49965528c51e79e3882),(158,p 0x19316a18b49955528c51e69a3082),(105,p 0x19316a18b49554f1cc51a5962882),(1105,p 0x19316a18b4954cf1cc51a58e1882),(158,p 0x19316a18b4954cf1cc51658e1882),(53,p 0x739c38a1082)] ?_
  decide +kernel

end Pure13L101

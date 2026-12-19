import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22615 : Forces 14 118 10 [3,1,0,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step22616 : Forces 14 118 10 [3,1,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5113c63182108)] ?_
  decide +kernel

theorem step22617 : Forces 14 118 10 [3,1,0,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xdb66a925534c831439882c518828c2)] ?_
  decide +kernel

theorem step42842 : Forces 14 118 11 [3,1,0,0,8,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step42843 : Forces 14 118 11 [3,1,10,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730939478c41862082902),(1,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step42844 : Forces 14 118 11 [3,1,0,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81868 : Forces 14 118 12 [3,1,0,0,8,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81869 : Forces 14 118 12 [3,1,11,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa497290714830941478c41862083102),(357,p 0x36d9aa495290712830941478c41862082902),(1072,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step81870 : Forces 14 118 12 [3,1,0,11,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step81871 : Forces 14 118 12 [3,1,0,0,8,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step81872 : Forces 14 118 12 [3,1,0,0,8,9,10,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step130152 : Forces 14 118 13 [3,1,0,0,8,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130153 : Forces 14 118 13 [3,1,12,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130154 : Forces 14 118 13 [3,1,0,12,8,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd524b9483894184a0a2c518828c2),(667,p 0x6cd524a928389418420a2c518828c2),(333,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step130155 : Forces 14 118 13 [3,1,0,0,8,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step130156 : Forces 14 118 13 [3,1,0,0,8,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81873 : Forces 14 118 12 [3,1,0,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130153⟩, step130154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130155⟩, True.intro⟩, step130156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42845 : Forces 14 118 11 [3,1,0,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81869⟩, step81870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81871⟩, True.intro⟩, step81872⟩, step81873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42846 : Forces 14 118 11 [3,1,0,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step42847 : Forces 14 118 11 [3,1,0,0,8,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255524e610728d2c518828c2)] ?_
  decide +kernel

theorem step42848 : Forces 14 118 11 [3,1,0,0,8,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22618 : Forces 14 118 10 [3,1,0,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42843⟩, step42844⟩, True.intro⟩, True.intro⟩, step42845⟩, step42846⟩, True.intro⟩, step42847⟩, step42848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42849 : Forces 14 118 11 [3,1,0,0,8,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step130157 : Forces 14 118 13 [3,1,10,0,8,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step130158 : Forces 14 118 13 [3,1,10,12,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step159208 : Forces 14 118 14 [3,1,10,0,8,12,9,0,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step159209 : Forces 14 118 14 [3,1,10,13,8,12,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step180393 : Forces 14 118 16 [3,1,10,0,8,12,9,13,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step180394 : Forces 14 118 16 [3,1,10,15,8,12,9,13,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step180395 : Forces 14 118 16 [3,1,10,0,8,12,9,13,6,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step180396 : Forces 14 118 16 [3,1,10,0,8,12,9,13,6,0,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step172965 : Forces 14 118 15 [3,1,10,0,8,12,9,13,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step180393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180395⟩, step180396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159210 : Forces 14 118 14 [3,1,10,0,8,12,9,13,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step172965
  decide +kernel

theorem step159211 : Forces 14 118 14 [3,1,10,0,8,12,9,0,6,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830841468a41852082902)] ?_
  decide +kernel

theorem step159212 : Forces 14 118 14 [3,1,10,0,8,12,9,0,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step130159 : Forces 14 118 13 [3,1,10,0,8,12,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159210⟩, True.intro⟩, step159211⟩, step159212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159213 : Forces 14 118 14 [3,1,10,0,8,0,9,12,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step159214 : Forces 14 118 14 [3,1,10,13,8,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step159215 : Forces 14 118 14 [3,1,10,0,8,13,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159216 : Forces 14 118 14 [3,1,10,0,8,0,9,12,6,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a862d24c831468a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step159217 : Forces 14 118 14 [3,1,10,0,8,0,9,12,6,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step130160 : Forces 14 118 13 [3,1,10,0,8,0,9,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159214⟩, True.intro⟩, step159215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159216⟩, step159217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130161 : Forces 14 118 13 [3,1,10,0,8,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step130162 : Forces 14 118 13 [3,1,10,0,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c731468a41852082902),(513,p 0xa94a49321071e318a2c420c2104),(1026,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step81874 : Forces 14 118 12 [3,1,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130158⟩, True.intro⟩, step130159⟩, True.intro⟩, step130160⟩, True.intro⟩, step130161⟩, step130162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42850 : Forces 14 118 11 [3,1,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step81874
  decide +kernel

theorem step42851 : Forces 14 118 11 [3,1,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81875 : Forces 14 118 12 [3,1,0,0,8,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81876 : Forces 14 118 12 [3,1,11,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa497290714830941478c41862083102),(357,p 0x36d9aa495290712830941478c41862082902),(1072,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step81877 : Forces 14 118 12 [3,1,0,11,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step81878 : Forces 14 118 12 [3,1,0,0,8,10,9,11,6,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step81879 : Forces 14 118 12 [3,1,0,0,8,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250610828d2c518828c2)] ?_
  decide +kernel

theorem step81880 : Forces 14 118 12 [3,1,0,0,8,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42852 : Forces 14 118 11 [3,1,0,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81876⟩, step81877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81878⟩, True.intro⟩, step81879⟩, step81880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81881 : Forces 14 118 12 [3,1,0,0,8,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81882 : Forces 14 118 12 [3,1,11,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d98a48a520528e4c831468a41852082902),(1,p 0xdaa52923c63142908)] ?_
  decide +kernel

theorem step81883 : Forces 14 118 12 [3,1,0,11,8,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step81884 : Forces 14 118 12 [3,1,0,0,8,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step81885 : Forces 14 118 12 [3,1,0,0,8,0,9,10,6,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81886 : Forces 14 118 12 [3,1,0,0,8,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42853 : Forces 14 118 11 [3,1,0,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81882⟩, step81883⟩, True.intro⟩, step81884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81885⟩, step81886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42854 : Forces 14 118 11 [3,1,0,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step81887 : Forces 14 118 12 [3,1,0,0,8,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step81888 : Forces 14 118 12 [3,1,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step81889 : Forces 14 118 12 [3,1,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step130163 : Forces 14 118 13 [3,1,0,0,8,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130164 : Forces 14 118 13 [3,1,12,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step130165 : Forces 14 118 13 [3,1,0,12,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step130166 : Forces 14 118 13 [3,1,0,0,8,11,9,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step130167 : Forces 14 118 13 [3,1,0,0,8,11,9,0,6,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step81890 : Forces 14 118 12 [3,1,0,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130164⟩, step130165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130166⟩, True.intro⟩, step130167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81891 : Forces 14 118 12 [3,1,0,0,8,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81892 : Forces 14 118 12 [3,1,0,0,8,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42855 : Forces 14 118 11 [3,1,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step81887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81888⟩, step81889⟩, True.intro⟩, step81890⟩, True.intro⟩, step81891⟩, True.intro⟩, step81892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22619 : Forces 14 118 10 [3,1,0,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42850⟩, step42851⟩, True.intro⟩, step42852⟩, True.intro⟩, step42853⟩, True.intro⟩, step42854⟩, step42855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42856 : Forces 14 118 11 [3,1,0,0,8,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step42857 : Forces 14 118 11 [3,1,10,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step81893 : Forces 14 118 12 [3,1,0,10,8,0,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step81894 : Forces 14 118 12 [3,1,11,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81895 : Forces 14 118 12 [3,1,0,10,8,11,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x36d9aa48d520a94730939441c834618830c2),(351,p 0x36d9aa48d520a92730939439c834618830c2),(526,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step81896 : Forces 14 118 12 [3,1,0,10,8,0,11,9,6,0,0,5,2] [] Required := by
  refine priced 9999 [(494,p 0x36d9aa48b520528e4c9314398834618828c2),(370,p 0x36d9aa48b520528e4c831439882c518828c2),(247,p 0x6d529491e318a24418818c2)] ?_
  decide +kernel

theorem step81897 : Forces 14 118 12 [3,1,0,10,8,0,0,9,6,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step81898 : Forces 14 118 12 [3,1,0,10,8,0,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step42858 : Forces 14 118 11 [3,1,0,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81894⟩, True.intro⟩, True.intro⟩, step81895⟩, step81896⟩, True.intro⟩, True.intro⟩, step81897⟩, step81898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42859 : Forces 14 118 11 [3,1,0,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step81899 : Forces 14 118 12 [3,1,0,0,8,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81900 : Forces 14 118 12 [3,1,11,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81901 : Forces 14 118 12 [3,1,0,11,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step81902 : Forces 14 118 12 [3,1,0,0,8,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step81903 : Forces 14 118 12 [3,1,0,0,8,0,10,9,6,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81904 : Forces 14 118 12 [3,1,0,0,8,0,10,9,6,0,11,5,2] [] Required := by
  refine priced 10002 [(741,p 0x1b354916a40a51c992628f2c518828c2),(740,p 0x54a52478c628b1c318818c2),(371,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step42860 : Forces 14 118 11 [3,1,0,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81900⟩, step81901⟩, True.intro⟩, step81902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81903⟩, step81904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42861 : Forces 14 118 11 [3,1,0,0,8,0,0,9,6,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42862 : Forces 14 118 11 [3,1,0,0,8,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22620 : Forces 14 118 10 [3,1,0,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42857⟩, step42858⟩, True.intro⟩, step42859⟩, step42860⟩, True.intro⟩, True.intro⟩, step42861⟩, step42862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22621 : Forces 14 118 10 [3,1,0,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4aaa990628d2c518828c2)] ?_
  decide +kernel

theorem step42863 : Forces 14 118 11 [3,1,0,0,8,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step42864 : Forces 14 118 11 [3,1,10,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step42865 : Forces 14 118 11 [3,1,0,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a925534c831439882c518828c2)] ?_
  decide +kernel

theorem step81905 : Forces 14 118 12 [3,1,0,0,8,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step81906 : Forces 14 118 12 [3,1,11,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(667,p 0x1b35492a990730739468a41852082102),(1333,p 0xb94a4933c73982108),(3333,p 0x44739c2108)] ?_
  decide +kernel

theorem step81907 : Forces 14 118 12 [3,1,0,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step130168 : Forces 14 118 13 [3,1,0,0,8,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130169 : Forces 14 118 13 [3,1,12,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130170 : Forces 14 118 13 [3,1,0,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step130171 : Forces 14 118 13 [3,1,0,0,8,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step130172 : Forces 14 118 13 [3,1,0,0,8,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step81908 : Forces 14 118 12 [3,1,0,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130169⟩, step130170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130171⟩, True.intro⟩, step130172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130173 : Forces 14 118 13 [3,1,0,0,8,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130174 : Forces 14 118 13 [3,1,12,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130175 : Forces 14 118 13 [3,1,0,12,8,10,0,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step159218 : Forces 14 118 14 [3,1,0,0,8,10,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159219 : Forces 14 118 14 [3,1,13,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180397 : Forces 14 118 16 [3,1,0,13,8,10,12,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180398 : Forces 14 118 16 [3,1,15,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180399 : Forces 14 118 16 [3,1,0,13,8,10,12,11,6,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172966 : Forces 14 118 15 [3,1,0,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159220 : Forces 14 118 14 [3,1,0,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172966
  decide +kernel

theorem step159221 : Forces 14 118 14 [3,1,0,0,8,10,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step130176 : Forces 14 118 13 [3,1,0,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159219⟩, step159220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130177 : Forces 14 118 13 [3,1,0,0,8,10,0,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step81909 : Forces 14 118 12 [3,1,0,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130174⟩, step130175⟩, True.intro⟩, True.intro⟩, step130176⟩, True.intro⟩, True.intro⟩, step130177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81910 : Forces 14 118 12 [3,1,0,0,8,10,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step42866 : Forces 14 118 11 [3,1,0,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81906⟩, step81907⟩, True.intro⟩, True.intro⟩, step81908⟩, step81909⟩, True.intro⟩, step81910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81911 : Forces 14 118 12 [3,1,0,0,8,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step81912 : Forces 14 118 12 [3,1,11,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1b35492a4a0e44731468a41852082902),(2500,p 0x294a1284063182108)] ?_
  decide +kernel

theorem step81913 : Forces 14 118 12 [3,1,0,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step130178 : Forces 14 118 13 [3,1,0,0,8,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130179 : Forces 14 118 13 [3,1,12,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130180 : Forces 14 118 13 [3,1,0,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd524b9483894184a0a2c518828c2),(667,p 0x6cd524a928389418420a2c518828c2),(333,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159222 : Forces 14 118 14 [3,1,0,0,8,11,10,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159223 : Forces 14 118 14 [3,1,13,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159224 : Forces 14 118 14 [3,1,0,13,8,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159225 : Forces 14 118 14 [3,1,0,0,8,11,10,12,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130181 : Forces 14 118 13 [3,1,0,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159223⟩, step159224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130182 : Forces 14 118 13 [3,1,0,0,8,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step81914 : Forces 14 118 12 [3,1,0,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130179⟩, step130180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130181⟩, True.intro⟩, step130182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130183 : Forces 14 118 13 [3,1,0,0,8,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step130184 : Forces 14 118 13 [3,1,12,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159226 : Forces 14 118 14 [3,1,0,12,8,0,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159227 : Forces 14 118 14 [3,1,13,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159228 : Forces 14 118 14 [3,1,0,12,8,13,10,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159229 : Forces 14 118 14 [3,1,0,12,8,0,10,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step130185 : Forces 14 118 13 [3,1,0,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159227⟩, True.intro⟩, True.intro⟩, step159228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130186 : Forces 14 118 13 [3,1,0,0,8,12,10,11,6,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step130187 : Forces 14 118 13 [3,1,0,0,8,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step81915 : Forces 14 118 12 [3,1,0,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130184⟩, step130185⟩, True.intro⟩, step130186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81916 : Forces 14 118 12 [3,1,0,0,8,0,10,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42867 : Forces 14 118 11 [3,1,0,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81912⟩, step81913⟩, True.intro⟩, step81914⟩, True.intro⟩, step81915⟩, True.intro⟩, step81916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42868 : Forces 14 118 11 [3,1,0,0,8,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42869 : Forces 14 118 11 [3,1,0,0,8,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step22622 : Forces 14 118 10 [3,1,0,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42864⟩, step42865⟩, True.intro⟩, step42866⟩, step42867⟩, step42868⟩, True.intro⟩, step42869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12161 : Forces 14 118 9 [3,1,0,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step22615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22616⟩, step22617⟩, True.intro⟩, step22618⟩, step22619⟩, step22620⟩, True.intro⟩, step22621⟩, step22622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22623 : Forces 14 118 10 [3,1,0,0,0,8,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22624 : Forces 14 118 10 [3,1,9,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae52924d11ce61a58841842082102),(1666,p 0xcaa52924cf1ce61a2108),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step42870 : Forces 14 118 11 [3,1,0,9,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step42871 : Forces 14 118 11 [3,1,10,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step42872 : Forces 14 118 11 [3,1,0,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81917 : Forces 14 118 12 [3,1,0,9,0,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81918 : Forces 14 118 12 [3,1,11,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step81919 : Forces 14 118 12 [3,1,0,9,11,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa4972907128309414420834618830c2),(313,p 0x1b6cd524b948389418420a34518828c2),(313,p 0x1b6cd524a948389418420a34518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step130188 : Forces 14 118 13 [3,1,0,9,0,8,10,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130189 : Forces 14 118 13 [3,1,12,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step130190 : Forces 14 118 13 [3,1,0,9,12,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130191 : Forces 14 118 13 [3,1,0,9,0,8,10,11,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step130192 : Forces 14 118 13 [3,1,0,9,0,8,10,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step81920 : Forces 14 118 12 [3,1,0,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130189⟩, True.intro⟩, step130190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130191⟩, step130192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81921 : Forces 14 118 12 [3,1,0,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad435692e520e290622394834618828c2),(1,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81922 : Forces 14 118 12 [3,1,0,9,0,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42873 : Forces 14 118 11 [3,1,0,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81918⟩, True.intro⟩, step81919⟩, True.intro⟩, True.intro⟩, step81920⟩, True.intro⟩, step81921⟩, step81922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81923 : Forces 14 118 12 [3,1,0,9,0,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81924 : Forces 14 118 12 [3,1,11,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step81925 : Forces 14 118 12 [3,1,0,9,11,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step130193 : Forces 14 118 13 [3,1,0,9,0,8,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130194 : Forces 14 118 13 [3,1,12,9,0,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step130195 : Forces 14 118 13 [3,1,0,9,12,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130196 : Forces 14 118 13 [3,1,0,9,0,8,11,10,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130197 : Forces 14 118 13 [3,1,0,9,0,8,11,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81926 : Forces 14 118 12 [3,1,0,9,0,8,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130194⟩, True.intro⟩, step130195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130196⟩, step130197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81927 : Forces 14 118 12 [3,1,0,9,0,8,0,10,6,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step81928 : Forces 14 118 12 [3,1,0,9,0,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42874 : Forces 14 118 11 [3,1,0,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81924⟩, True.intro⟩, step81925⟩, True.intro⟩, step81926⟩, True.intro⟩, True.intro⟩, step81927⟩, step81928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42875 : Forces 14 118 11 [3,1,0,9,0,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d524e622394834518828c2),(527,p 0x6cd5a86ad255524e61e31482c518828c2)] ?_
  decide +kernel

theorem step81929 : Forces 14 118 12 [3,1,0,9,0,8,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step81930 : Forces 14 118 12 [3,1,11,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step81931 : Forces 14 118 12 [3,1,0,9,11,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 42 [(1,p 0x1b354936a92730939441c834618830c2),(1,p 0x1b35492ea92730939439c834618830c2),(2,p 0x1b35492a992730839439c82c518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step130198 : Forces 14 118 13 [3,1,0,9,0,8,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130199 : Forces 14 118 13 [3,1,12,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step159230 : Forces 14 118 14 [3,1,0,9,12,8,11,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159231 : Forces 14 118 14 [3,1,13,9,12,8,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159232 : Forces 14 118 14 [3,1,0,9,12,8,11,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159233 : Forces 14 118 14 [3,1,0,9,12,8,11,0,6,13,10,5,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step130200 : Forces 14 118 13 [3,1,0,9,12,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159232⟩, True.intro⟩, step159233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159234 : Forces 14 118 14 [3,1,0,9,0,8,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159235 : Forces 14 118 14 [3,1,13,9,0,8,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step172967 : Forces 14 118 15 [3,1,0,9,13,8,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172968 : Forces 14 118 15 [3,1,14,9,13,8,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step172969 : Forces 14 118 15 [3,1,0,9,13,8,11,12,6,14,10,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159236 : Forces 14 118 14 [3,1,0,9,13,8,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step172967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159237 : Forces 14 118 14 [3,1,0,9,0,8,11,12,6,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step130201 : Forces 14 118 13 [3,1,0,9,0,8,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159235⟩, True.intro⟩, step159236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130202 : Forces 14 118 13 [3,1,0,9,0,8,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81932 : Forces 14 118 12 [3,1,0,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130199⟩, True.intro⟩, step130200⟩, True.intro⟩, True.intro⟩, step130201⟩, True.intro⟩, step130202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81933 : Forces 14 118 12 [3,1,0,9,0,8,0,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step81934 : Forces 14 118 12 [3,1,0,9,0,8,0,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42876 : Forces 14 118 11 [3,1,0,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step81929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81930⟩, True.intro⟩, step81931⟩, True.intro⟩, step81932⟩, step81933⟩, True.intro⟩, step81934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22625 : Forces 14 118 10 [3,1,0,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42871⟩, True.intro⟩, step42872⟩, True.intro⟩, step42873⟩, step42874⟩, True.intro⟩, step42875⟩, step42876⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30261 : Forces 14 118 11 [1,3,0,0,0,7,9,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55809 : Forces 14 118 12 [1,3,10,0,0,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step96141 : Forces 14 118 13 [1,3,10,11,0,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step96142 : Forces 14 118 13 [1,3,10,11,12,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96143 : Forces 14 118 13 [1,3,10,11,0,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step96144 : Forces 14 118 13 [1,3,10,11,0,7,9,0,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step96145 : Forces 14 118 13 [1,3,10,11,0,7,9,0,5,0,12,6,2] [] Required := by
  refine priced 10002 [(667,p 0xd9aa495250712830f1ca40a51852882942),(1333,p 0xb94a49325071a2948)] ?_
  decide +kernel

theorem step55810 : Forces 14 118 12 [1,3,10,11,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96142⟩, True.intro⟩, True.intro⟩, step96143⟩, True.intro⟩, step96144⟩, step96145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96146 : Forces 14 118 13 [1,3,10,0,11,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96147 : Forces 14 118 13 [1,3,10,12,11,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96148 : Forces 14 118 13 [1,3,10,0,11,7,9,12,5,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242108),(667,p 0x1954a5242108)] ?_
  decide +kernel

theorem step96149 : Forces 14 118 13 [1,3,10,0,11,7,9,0,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step96150 : Forces 14 118 13 [1,3,10,0,11,7,9,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step55811 : Forces 14 118 12 [1,3,10,0,11,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96148⟩, True.intro⟩, step96149⟩, step96150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55812 : Forces 14 118 12 [1,3,10,0,0,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55813 : Forces 14 118 12 [1,3,10,0,0,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55814 : Forces 14 118 12 [1,3,10,0,0,7,9,0,5,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4894206922106)] ?_
  decide +kernel

theorem step30262 : Forces 14 118 11 [1,3,10,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55810⟩, step55811⟩, True.intro⟩, True.intro⟩, step55812⟩, True.intro⟩, step55813⟩, step55814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55815 : Forces 14 118 12 [1,3,0,10,0,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96151 : Forces 14 118 13 [1,3,11,10,0,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step96152 : Forces 14 118 13 [1,3,11,10,12,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96153 : Forces 14 118 13 [1,3,11,10,0,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step137999 : Forces 14 118 14 [1,3,11,10,0,7,9,0,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step138000 : Forces 14 118 14 [1,3,11,10,13,7,9,0,5,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step138001 : Forces 14 118 14 [1,3,11,10,0,7,9,13,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step138002 : Forces 14 118 14 [1,3,11,10,0,7,9,0,5,12,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step96154 : Forces 14 118 13 [1,3,11,10,0,7,9,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step137999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138000⟩, True.intro⟩, True.intro⟩, step138001⟩, True.intro⟩, True.intro⟩, step138002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96155 : Forces 14 118 13 [1,3,11,10,0,7,9,0,5,0,12,6,2] [] Required := by
  refine priced 10002 [(667,p 0xd9aa495250712830f1ca40a51852882942),(1333,p 0xb94a49325071a2948)] ?_
  decide +kernel

theorem step55816 : Forces 14 118 12 [1,3,11,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96152⟩, True.intro⟩, True.intro⟩, step96153⟩, True.intro⟩, step96154⟩, step96155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96156 : Forces 14 118 13 [1,3,0,10,11,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96157 : Forces 14 118 13 [1,3,12,10,11,7,9,0,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96158 : Forces 14 118 13 [1,3,0,10,11,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step96159 : Forces 14 118 13 [1,3,0,10,11,7,9,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96160 : Forces 14 118 13 [1,3,0,10,11,7,9,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step55817 : Forces 14 118 12 [1,3,0,10,11,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96158⟩, True.intro⟩, step96159⟩, step96160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55818 : Forces 14 118 12 [1,3,0,10,0,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55819 : Forces 14 118 12 [1,3,0,10,0,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step96161 : Forces 14 118 13 [1,3,0,10,0,7,9,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96162 : Forces 14 118 13 [1,3,12,10,0,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96163 : Forces 14 118 13 [1,3,0,10,12,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step96164 : Forces 14 118 13 [1,3,0,10,0,7,9,12,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step96165 : Forces 14 118 13 [1,3,0,10,0,7,9,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55820 : Forces 14 118 12 [1,3,0,10,0,7,9,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96162⟩, True.intro⟩, step96163⟩, True.intro⟩, True.intro⟩, step96164⟩, True.intro⟩, step96165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30263 : Forces 14 118 11 [1,3,0,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55816⟩, True.intro⟩, step55817⟩, True.intro⟩, True.intro⟩, step55818⟩, True.intro⟩, step55819⟩, step55820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55821 : Forces 14 118 12 [1,3,0,0,10,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step96166 : Forces 14 118 13 [1,3,11,0,10,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96167 : Forces 14 118 13 [1,3,11,12,10,7,9,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step96168 : Forces 14 118 13 [1,3,11,0,10,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step96169 : Forces 14 118 13 [1,3,11,0,10,7,9,0,5,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96170 : Forces 14 118 13 [1,3,11,0,10,7,9,0,5,0,12,6,2] [] Required := by
  refine priced 9998 [(588,p 0xd9aa495250712830941478c41862083102),(2353,p 0xa94a4894202108)] ?_
  decide +kernel

theorem step55822 : Forces 14 118 12 [1,3,11,0,10,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96168⟩, True.intro⟩, step96169⟩, step96170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96171 : Forces 14 118 13 [1,3,0,11,10,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96172 : Forces 14 118 13 [1,3,12,11,10,7,9,0,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96173 : Forces 14 118 13 [1,3,0,11,10,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step96174 : Forces 14 118 13 [1,3,0,11,10,7,9,0,5,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step138003 : Forces 14 118 14 [1,3,0,11,10,7,9,0,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138004 : Forces 14 118 14 [1,3,13,11,10,7,9,0,5,0,12,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step138005 : Forces 14 118 14 [1,3,0,11,10,7,9,13,5,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step138006 : Forces 14 118 14 [1,3,0,11,10,7,9,0,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96175 : Forces 14 118 13 [1,3,0,11,10,7,9,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138005⟩, True.intro⟩, step138006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55823 : Forces 14 118 12 [1,3,0,11,10,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96173⟩, True.intro⟩, step96174⟩, step96175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55824 : Forces 14 118 12 [1,3,0,0,10,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55825 : Forces 14 118 12 [1,3,0,0,10,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55826 : Forces 14 118 12 [1,3,0,0,10,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30264 : Forces 14 118 11 [1,3,0,0,10,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55822⟩, step55823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55824⟩, True.intro⟩, step55825⟩, step55826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55827 : Forces 14 118 12 [1,3,0,0,0,7,9,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step55828 : Forces 14 118 12 [1,3,11,0,0,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step96176 : Forces 14 118 13 [1,3,0,11,0,7,9,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96177 : Forces 14 118 13 [1,3,12,11,0,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96178 : Forces 14 118 13 [1,3,0,11,12,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step96179 : Forces 14 118 13 [1,3,0,11,0,7,9,10,5,12,0,6,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step138007 : Forces 14 118 14 [1,3,0,11,0,7,9,10,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138008 : Forces 14 118 14 [1,3,13,11,0,7,9,10,5,0,12,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step138009 : Forces 14 118 14 [1,3,0,11,13,7,9,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step138010 : Forces 14 118 14 [1,3,0,11,0,7,9,10,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96180 : Forces 14 118 13 [1,3,0,11,0,7,9,10,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138008⟩, True.intro⟩, step138009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55829 : Forces 14 118 12 [1,3,0,11,0,7,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96177⟩, True.intro⟩, step96178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96179⟩, step96180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55830 : Forces 14 118 12 [1,3,0,0,11,7,9,10,5,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step55831 : Forces 14 118 12 [1,3,0,0,0,7,9,10,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55832 : Forces 14 118 12 [1,3,0,0,0,7,9,10,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30265 : Forces 14 118 11 [1,3,0,0,0,7,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55828⟩, step55829⟩, step55830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55831⟩, step55832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55833 : Forces 14 118 12 [1,3,0,0,0,7,9,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step55834 : Forces 14 118 12 [1,3,11,0,0,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step96181 : Forces 14 118 13 [1,3,0,11,0,7,9,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96182 : Forces 14 118 13 [1,3,12,11,0,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96183 : Forces 14 118 13 [1,3,0,11,12,7,9,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96184 : Forces 14 118 13 [1,3,0,11,0,7,9,12,5,10,0,6,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96185 : Forces 14 118 13 [1,3,0,11,0,7,9,0,5,10,12,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55835 : Forces 14 118 12 [1,3,0,11,0,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96182⟩, True.intro⟩, step96183⟩, True.intro⟩, True.intro⟩, step96184⟩, True.intro⟩, True.intro⟩, step96185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96186 : Forces 14 118 13 [1,3,0,0,11,7,9,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96187 : Forces 14 118 13 [1,3,12,0,11,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96188 : Forces 14 118 13 [1,3,0,12,11,7,9,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96189 : Forces 14 118 13 [1,3,0,0,11,7,9,12,5,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step96190 : Forces 14 118 13 [1,3,0,0,11,7,9,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step55836 : Forces 14 118 12 [1,3,0,0,11,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96187⟩, step96188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96189⟩, True.intro⟩, True.intro⟩, step96190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55837 : Forces 14 118 12 [1,3,0,0,0,7,9,11,5,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55838 : Forces 14 118 12 [1,3,0,0,0,7,9,0,5,10,11,6,2] [] Required := by
  refine priced 10002 [(113,p 0x6ca41c520c54f34618830c2),(440,p 0x5ca41c4a0c44f34518828c2),(11,p 0x54941c420c44d24418820c2),(599,p 0x54941c420c3cd24418820c2),(11,p 0x54841c420c3cb24318818c2),(180,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step30266 : Forces 14 118 11 [1,3,0,0,0,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55834⟩, step55835⟩, step55836⟩, True.intro⟩, True.intro⟩, step55837⟩, True.intro⟩, True.intro⟩, step55838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30267 : Forces 14 118 11 [1,3,0,0,0,7,9,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step16403 : Forces 14 118 10 [1,3,0,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30262⟩, step30263⟩, step30264⟩, True.intro⟩, True.intro⟩, step30265⟩, True.intro⟩, step30266⟩, step30267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30268 : Forces 14 118 11 [1,3,0,0,0,7,0,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30269 : Forces 14 118 11 [1,3,10,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step55839 : Forces 14 118 12 [1,3,0,10,0,7,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step55840 : Forces 14 118 12 [1,3,11,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55841 : Forces 14 118 12 [1,3,0,10,11,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step96191 : Forces 14 118 13 [1,3,0,10,0,7,11,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96192 : Forces 14 118 13 [1,3,12,10,0,7,11,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step96193 : Forces 14 118 13 [1,3,0,10,12,7,11,9,5,0,0,6,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step96194 : Forces 14 118 13 [1,3,0,10,0,7,11,9,5,12,0,6,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96195 : Forces 14 118 13 [1,3,0,10,0,7,11,9,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55842 : Forces 14 118 12 [1,3,0,10,0,7,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96192⟩, True.intro⟩, step96193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96194⟩, step96195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55843 : Forces 14 118 12 [1,3,0,10,0,7,0,9,5,11,0,6,2] [] Required := by
  refine priced 10002 [(573,p 0x366ad435691ab41528e626394834618830c2),(104,p 0x1b356a18b49524e61e314824418820c2),(208,p 0x1b356a16b49324e61a314824418820c2),(209,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step96196 : Forces 14 118 13 [1,3,0,10,0,7,0,9,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step96197 : Forces 14 118 13 [1,3,12,10,0,7,0,9,5,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce61a2948)] ?_
  decide +kernel

theorem step96198 : Forces 14 118 13 [1,3,0,10,12,7,0,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step96199 : Forces 14 118 13 [1,3,0,10,0,7,12,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step96200 : Forces 14 118 13 [1,3,0,10,0,7,0,9,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55844 : Forces 14 118 12 [1,3,0,10,0,7,0,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96197⟩, True.intro⟩, step96198⟩, True.intro⟩, step96199⟩, True.intro⟩, True.intro⟩, step96200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30270 : Forces 14 118 11 [1,3,0,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55840⟩, True.intro⟩, step55841⟩, True.intro⟩, step55842⟩, True.intro⟩, True.intro⟩, step55843⟩, step55844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55845 : Forces 14 118 12 [1,3,0,0,10,7,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step55846 : Forces 14 118 12 [1,3,11,0,10,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55847 : Forces 14 118 12 [1,3,0,11,10,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939449c834618830c2),(416,p 0x36d9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step96201 : Forces 14 118 13 [1,3,0,0,10,7,11,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step96202 : Forces 14 118 13 [1,3,12,0,10,7,11,9,5,0,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0xdb66a92314814a38a51878c41862083102),(1177,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step96203 : Forces 14 118 13 [1,3,0,12,10,7,11,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step96204 : Forces 14 118 13 [1,3,0,0,10,7,11,9,5,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96205 : Forces 14 118 13 [1,3,0,0,10,7,11,9,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55848 : Forces 14 118 12 [1,3,0,0,10,7,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96202⟩, step96203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96204⟩, step96205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55849 : Forces 14 118 12 [1,3,0,0,10,7,0,9,5,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step55850 : Forces 14 118 12 [1,3,0,0,10,7,0,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30271 : Forces 14 118 11 [1,3,0,0,10,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55846⟩, step55847⟩, True.intro⟩, True.intro⟩, step55848⟩, True.intro⟩, True.intro⟩, step55849⟩, step55850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55851 : Forces 14 118 12 [1,3,0,0,0,7,10,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step55852 : Forces 14 118 12 [1,3,11,0,0,7,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step96206 : Forces 14 118 13 [1,3,0,11,0,7,10,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96207 : Forces 14 118 13 [1,3,12,11,0,7,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step96208 : Forces 14 118 13 [1,3,0,11,12,7,10,9,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step96209 : Forces 14 118 13 [1,3,0,11,0,7,10,9,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step138011 : Forces 14 118 14 [1,3,0,11,0,7,10,9,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138012 : Forces 14 118 14 [1,3,13,11,0,7,10,9,5,0,12,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step138013 : Forces 14 118 14 [1,3,0,11,13,7,10,9,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step138014 : Forces 14 118 14 [1,3,0,11,0,7,10,9,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96210 : Forces 14 118 13 [1,3,0,11,0,7,10,9,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138012⟩, True.intro⟩, step138013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55853 : Forces 14 118 12 [1,3,0,11,0,7,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96207⟩, True.intro⟩, step96208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96209⟩, step96210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55854 : Forces 14 118 12 [1,3,0,0,11,7,10,9,5,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step55855 : Forces 14 118 12 [1,3,0,0,0,7,10,9,5,11,0,6,2] [] Required := by
  refine priced 10003 [(488,p 0xd9ab50d5a45ad04cf34518828c2),(732,p 0x6cc5a85ad23cd24418820c2),(243,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step55856 : Forces 14 118 12 [1,3,0,0,0,7,10,9,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30272 : Forces 14 118 11 [1,3,0,0,0,7,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55852⟩, step55853⟩, step55854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55855⟩, step55856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30273 : Forces 14 118 11 [1,3,0,0,0,7,0,9,5,10,0,6,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step55857 : Forces 14 118 12 [1,3,0,0,0,7,0,9,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step55858 : Forces 14 118 12 [1,3,11,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step96211 : Forces 14 118 13 [1,3,0,11,0,7,0,9,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step96212 : Forces 14 118 13 [1,3,12,11,0,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step138015 : Forces 14 118 14 [1,3,0,11,12,7,0,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step138016 : Forces 14 118 14 [1,3,13,11,12,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174929 : Forces 14 118 16 [1,3,0,11,12,7,13,9,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174930 : Forces 14 118 16 [1,3,15,11,12,7,13,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174931 : Forces 14 118 16 [1,3,0,11,12,7,13,9,5,15,10,6,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step163968 : Forces 14 118 15 [1,3,0,11,12,7,13,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138017 : Forces 14 118 14 [1,3,0,11,12,7,13,9,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step163968
  decide +kernel

theorem step138018 : Forces 14 118 14 [1,3,0,11,12,7,0,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96213 : Forces 14 118 13 [1,3,0,11,12,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138017⟩, True.intro⟩, True.intro⟩, step138018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138019 : Forces 14 118 14 [1,3,0,11,0,7,12,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138020 : Forces 14 118 14 [1,3,13,11,0,7,12,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174932 : Forces 14 118 16 [1,3,0,11,13,7,12,9,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174933 : Forces 14 118 16 [1,3,15,11,13,7,12,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174934 : Forces 14 118 16 [1,3,0,11,13,7,12,9,5,15,10,6,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step163969 : Forces 14 118 15 [1,3,0,11,13,7,12,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138021 : Forces 14 118 14 [1,3,0,11,13,7,12,9,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step163969
  decide +kernel

theorem step138022 : Forces 14 118 14 [1,3,0,11,0,7,12,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96214 : Forces 14 118 13 [1,3,0,11,0,7,12,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138020⟩, True.intro⟩, step138021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96215 : Forces 14 118 13 [1,3,0,11,0,7,0,9,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55859 : Forces 14 118 12 [1,3,0,11,0,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step96211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96212⟩, True.intro⟩, step96213⟩, True.intro⟩, step96214⟩, True.intro⟩, True.intro⟩, step96215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55860 : Forces 14 118 12 [1,3,0,0,11,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step55861 : Forces 14 118 12 [1,3,0,0,0,7,11,9,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step55862 : Forces 14 118 12 [1,3,0,0,0,7,0,9,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30274 : Forces 14 118 11 [1,3,0,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55858⟩, step55859⟩, step55860⟩, True.intro⟩, step55861⟩, True.intro⟩, True.intro⟩, step55862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16404 : Forces 14 118 10 [1,3,0,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30269⟩, step30270⟩, step30271⟩, True.intro⟩, step30272⟩, True.intro⟩, True.intro⟩, step30273⟩, step30274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30275 : Forces 14 118 11 [1,3,0,0,0,7,0,0,5,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30276 : Forces 14 118 11 [1,3,10,0,0,7,0,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step30277 : Forces 14 118 11 [1,3,0,10,0,7,0,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step55863 : Forces 14 118 12 [1,3,0,0,10,7,0,0,5,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step55864 : Forces 14 118 12 [1,3,11,0,10,7,0,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step55865 : Forces 14 118 12 [1,3,0,11,10,7,0,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step96216 : Forces 14 118 13 [1,3,0,0,10,7,11,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96217 : Forces 14 118 13 [1,3,12,0,10,7,11,0,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step96218 : Forces 14 118 13 [1,3,0,12,10,7,11,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96219 : Forces 14 118 13 [1,3,0,0,10,7,11,12,5,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step96220 : Forces 14 118 13 [1,3,0,0,10,7,11,0,5,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55866 : Forces 14 118 12 [1,3,0,0,10,7,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96217⟩, step96218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96219⟩, True.intro⟩, True.intro⟩, step96220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55867 : Forces 14 118 12 [1,3,0,0,10,7,0,11,5,9,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step55868 : Forces 14 118 12 [1,3,0,0,10,7,0,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30278 : Forces 14 118 11 [1,3,0,0,10,7,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step55863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55864⟩, step55865⟩, True.intro⟩, True.intro⟩, step55866⟩, step55867⟩, True.intro⟩, True.intro⟩, step55868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55869 : Forces 14 118 12 [1,3,0,0,0,7,10,0,5,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step55870 : Forces 14 118 12 [1,3,11,0,0,7,10,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step96221 : Forces 14 118 13 [1,3,0,11,0,7,10,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step138023 : Forces 14 118 14 [1,3,12,11,0,7,10,0,5,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step138024 : Forces 14 118 14 [1,3,12,11,13,7,10,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step138025 : Forces 14 118 14 [1,3,12,11,0,7,10,13,5,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step138026 : Forces 14 118 14 [1,3,12,11,0,7,10,0,5,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step96222 : Forces 14 118 13 [1,3,12,11,0,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step138023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138024⟩, True.intro⟩, True.intro⟩, step138025⟩, True.intro⟩, True.intro⟩, step138026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96223 : Forces 14 118 13 [1,3,0,11,12,7,10,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96224 : Forces 14 118 13 [1,3,0,11,0,7,10,12,5,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96225 : Forces 14 118 13 [1,3,0,11,0,7,10,0,5,9,12,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55871 : Forces 14 118 12 [1,3,0,11,0,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96222⟩, True.intro⟩, step96223⟩, True.intro⟩, True.intro⟩, step96224⟩, True.intro⟩, True.intro⟩, step96225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96226 : Forces 14 118 13 [1,3,0,0,11,7,10,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96227 : Forces 14 118 13 [1,3,12,0,11,7,10,0,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step96228 : Forces 14 118 13 [1,3,0,12,11,7,10,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96229 : Forces 14 118 13 [1,3,0,0,11,7,10,12,5,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96230 : Forces 14 118 13 [1,3,0,0,11,7,10,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step55872 : Forces 14 118 12 [1,3,0,0,11,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96227⟩, step96228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96229⟩, True.intro⟩, True.intro⟩, step96230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55873 : Forces 14 118 12 [1,3,0,0,0,7,10,11,5,9,0,6,2] [] Required := by
  refine priced 10003 [(488,p 0xd9ab50d5a45ad04cf34518828c2),(732,p 0x6cc5a85ad23cd24418820c2),(243,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step55874 : Forces 14 118 12 [1,3,0,0,0,7,10,0,5,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30279 : Forces 14 118 11 [1,3,0,0,0,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step55869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55870⟩, step55871⟩, step55872⟩, True.intro⟩, True.intro⟩, step55873⟩, True.intro⟩, True.intro⟩, step55874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30280 : Forces 14 118 11 [1,3,0,0,0,7,0,10,5,9,0,6,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step30281 : Forces 14 118 11 [1,3,0,0,0,7,0,0,5,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step16405 : Forces 14 118 10 [1,3,0,0,0,7,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step30275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30276⟩, step30277⟩, step30278⟩, True.intro⟩, step30279⟩, step30280⟩, True.intro⟩, True.intro⟩, step30281⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

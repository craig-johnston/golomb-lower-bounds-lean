import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step139883 : Forces 13 101 11 [1,4,0,0,6,0,3,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step139884 : Forces 13 101 11 [1,4,10,0,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step217217 : Forces 13 101 12 [1,4,0,10,6,0,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217218 : Forces 13 101 12 [1,4,11,10,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step217219 : Forces 13 101 12 [1,4,0,10,6,11,3,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step310217 : Forces 13 101 13 [1,4,0,10,6,0,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310218 : Forces 13 101 13 [1,4,12,10,6,0,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310219 : Forces 13 101 13 [1,4,0,10,6,12,3,11,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310220 : Forces 13 101 13 [1,4,0,10,6,0,3,11,12,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217220 : Forces 13 101 12 [1,4,0,10,6,0,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step310217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310218⟩, True.intro⟩, True.intro⟩, step310219⟩, True.intro⟩, True.intro⟩, step310220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310221 : Forces 13 101 13 [1,4,0,10,6,0,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310222 : Forces 13 101 13 [1,4,12,10,6,0,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310223 : Forces 13 101 13 [1,4,0,10,6,12,3,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310224 : Forces 13 101 13 [1,4,0,10,6,0,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217221 : Forces 13 101 12 [1,4,0,10,6,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step310221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310222⟩, True.intro⟩, True.intro⟩, step310223⟩, True.intro⟩, step310224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139885 : Forces 13 101 11 [1,4,0,10,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step217217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217218⟩, True.intro⟩, True.intro⟩, step217219⟩, True.intro⟩, step217220⟩, step217221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139886 : Forces 13 101 11 [1,4,0,0,6,10,3,0,0,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1344841c2908)] ?_
  decide +kernel

theorem step217222 : Forces 13 101 12 [1,4,0,0,6,0,3,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217223 : Forces 13 101 12 [1,4,11,0,6,0,3,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step217224 : Forces 13 101 12 [1,4,0,11,6,0,3,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step217225 : Forces 13 101 12 [1,4,0,0,6,11,3,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217226 : Forces 13 101 12 [1,4,0,0,6,0,3,10,11,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step139887 : Forces 13 101 11 [1,4,0,0,6,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step217222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217223⟩, step217224⟩, True.intro⟩, step217225⟩, True.intro⟩, True.intro⟩, step217226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217227 : Forces 13 101 12 [1,4,0,0,6,0,3,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217228 : Forces 13 101 12 [1,4,11,0,6,0,3,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step217229 : Forces 13 101 12 [1,4,0,11,6,0,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step217230 : Forces 13 101 12 [1,4,0,0,6,11,3,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217231 : Forces 13 101 12 [1,4,0,0,6,0,3,11,10,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step139888 : Forces 13 101 11 [1,4,0,0,6,0,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step217227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217228⟩, step217229⟩, True.intro⟩, step217230⟩, True.intro⟩, step217231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79458 : Forces 13 101 10 [1,4,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step139883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139884⟩, step139885⟩, True.intro⟩, step139886⟩, True.intro⟩, step139887⟩, step139888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37774 : Forces 13 101 9 [1,4,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step79458
  decide +kernel

theorem step16930 : Forces 13 101 8 [1,4,0,0,0,6,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step16931 : Forces 13 101 8 [1,4,7,0,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xcb2aa64a0e21061e58841842082102),(1666,p 0x1955521081a2108)] ?_
  decide +kernel

theorem step37775 : Forces 13 101 9 [1,4,0,7,0,6,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step37776 : Forces 13 101 9 [1,4,8,7,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x659655290712831120a40e51872883942),(530,p 0xcb2ca64a0e25061e3148),(455,p 0xcb2ca64a0e21061e3148),(530,p 0xcb2aa64a0e21061e3148),(379,p 0x6594d321071a2948)] ?_
  decide +kernel

theorem step37777 : Forces 13 101 9 [1,4,0,7,8,6,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step37778 : Forces 13 101 9 [1,4,0,7,0,6,3,8,0,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x65964a4a0524e25262239482c418820c2),(263,p 0x65954a4a04a4e252622394824418820c2),(790,p 0x32caa4a5025271e314824418820c2),(526,p 0xcaa4a52),(790,p 0x325294)] ?_
  decide +kernel

theorem step37779 : Forces 13 101 9 [1,4,0,7,0,6,3,0,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step139889 : Forces 13 101 11 [1,4,0,7,0,6,3,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step139890 : Forces 13 101 11 [1,4,10,7,0,6,3,0,0,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step139891 : Forces 13 101 11 [1,4,0,7,10,6,3,0,0,8,0,2] [] Required := by
  refine priced 10001 [(909,p 0x19316a32a928388418420a24418820c2),(455,p 0xc98b5194c941c420c24418820c2),(454,p 0xc98b51544841c420c24318818c2)] ?_
  decide +kernel

theorem step217232 : Forces 13 101 12 [1,4,0,7,0,6,3,10,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step217233 : Forces 13 101 12 [1,4,11,7,0,6,3,10,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e3148),(833,p 0x3262d454a4a0314a)] ?_
  decide +kernel

theorem step217234 : Forces 13 101 12 [1,4,0,7,11,6,3,10,0,8,0,2] [] Required := by
  refine priced 10001 [(123,p 0x19316a326250312718930a494524844718838c2),(164,p 0xc98b519312814938a4984a4a44718838c2),(1803,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step217235 : Forces 13 101 12 [1,4,0,7,0,6,3,10,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step217236 : Forces 13 101 12 [1,4,0,7,0,6,3,10,0,8,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step139892 : Forces 13 101 11 [1,4,0,7,0,6,3,10,0,8,0,2] [] Required := by
  refine splitGap ?_ step217232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217233⟩, True.intro⟩, step217234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217235⟩, True.intro⟩, step217236⟩, True.intro⟩
  decide +kernel

theorem step139893 : Forces 13 101 11 [1,4,0,7,0,6,3,0,10,8,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step217237 : Forces 13 101 12 [1,4,0,7,0,6,3,0,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217238 : Forces 13 101 12 [1,4,11,7,0,6,3,0,0,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step217239 : Forces 13 101 12 [1,4,0,7,11,6,3,0,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217240 : Forces 13 101 12 [1,4,0,7,0,6,3,11,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step217241 : Forces 13 101 12 [1,4,0,7,0,6,3,0,11,8,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step139894 : Forces 13 101 11 [1,4,0,7,0,6,3,0,0,8,10,2] [] Required := by
  refine splitGap ?_ step217237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217238⟩, True.intro⟩, step217239⟩, True.intro⟩, True.intro⟩, step217240⟩, step217241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79459 : Forces 13 101 10 [1,4,0,7,0,6,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step139889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139890⟩, True.intro⟩, step139891⟩, True.intro⟩, True.intro⟩, step139892⟩, step139893⟩, True.intro⟩, step139894⟩, True.intro⟩
  decide +kernel

theorem step37780 : Forces 13 101 9 [1,4,0,7,0,6,3,0,0,8,0,2] [] Required := by
  refine advance 5 7 ?_ step79459
  decide +kernel

theorem step217242 : Forces 13 101 12 [1,4,0,7,0,6,3,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217243 : Forces 13 101 12 [1,4,11,7,0,6,3,0,0,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x32aa64a0e21061e3148)] ?_
  decide +kernel

theorem step310225 : Forces 13 101 13 [1,4,0,7,11,6,3,0,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step310226 : Forces 13 101 13 [1,4,12,7,11,6,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310227 : Forces 13 101 13 [1,4,0,7,11,6,3,12,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x32b92940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step310228 : Forces 13 101 13 [1,4,0,7,11,6,3,0,12,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x64c5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step310229 : Forces 13 101 13 [1,4,0,7,11,6,3,0,0,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step217244 : Forces 13 101 12 [1,4,0,7,11,6,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step310225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310227⟩, step310228⟩, step310229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310230 : Forces 13 101 13 [1,4,0,7,0,6,3,11,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step310231 : Forces 13 101 13 [1,4,12,7,0,6,3,11,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x65525281e2948)] ?_
  decide +kernel

theorem step310232 : Forces 13 101 13 [1,4,0,7,12,6,3,11,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x32b92940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step381781 : Forces 13 101 14 [1,4,0,7,0,6,3,11,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381782 : Forces 13 101 14 [1,4,13,7,0,6,3,11,12,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step381783 : Forces 13 101 14 [1,4,0,7,13,6,3,11,12,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step381784 : Forces 13 101 14 [1,4,0,7,0,6,3,11,12,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step310233 : Forces 13 101 13 [1,4,0,7,0,6,3,11,12,0,8,2] [] Required := by
  refine splitGap ?_ step381781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381782⟩, True.intro⟩, step381783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310234 : Forces 13 101 13 [1,4,0,7,0,6,3,11,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step217245 : Forces 13 101 12 [1,4,0,7,0,6,3,11,0,0,8,2] [] Required := by
  refine splitGap ?_ step310230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310231⟩, True.intro⟩, step310232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310233⟩, step310234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310235 : Forces 13 101 13 [1,4,0,7,0,6,3,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step310236 : Forces 13 101 13 [1,4,12,7,0,6,3,0,11,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step381785 : Forces 13 101 14 [1,4,0,7,12,6,3,0,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381786 : Forces 13 101 14 [1,4,13,7,12,6,3,0,11,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step381787 : Forces 13 101 14 [1,4,0,7,12,6,3,13,11,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step381788 : Forces 13 101 14 [1,4,0,7,12,6,3,0,11,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step310237 : Forces 13 101 13 [1,4,0,7,12,6,3,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step381785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381787⟩, True.intro⟩, step381788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381789 : Forces 13 101 14 [1,4,0,7,0,6,3,12,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381790 : Forces 13 101 14 [1,4,13,7,0,6,3,12,11,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x1931491e3148),(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step381791 : Forces 13 101 14 [1,4,0,7,13,6,3,12,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step381792 : Forces 13 101 14 [1,4,0,7,0,6,3,12,11,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step310238 : Forces 13 101 13 [1,4,0,7,0,6,3,12,11,0,8,2] [] Required := by
  refine splitGap ?_ step381789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381790⟩, True.intro⟩, step381791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381793 : Forces 13 101 14 [1,4,0,7,0,6,3,0,11,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381794 : Forces 13 101 14 [1,4,13,7,0,6,3,0,11,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step381795 : Forces 13 101 14 [1,4,0,7,13,6,3,0,11,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step381796 : Forces 13 101 14 [1,4,0,7,0,6,3,13,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step310239 : Forces 13 101 13 [1,4,0,7,0,6,3,0,11,12,8,2] [] Required := by
  refine splitGap ?_ step381793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381794⟩, True.intro⟩, step381795⟩, True.intro⟩, True.intro⟩, step381796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217246 : Forces 13 101 12 [1,4,0,7,0,6,3,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step310235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310236⟩, True.intro⟩, step310237⟩, True.intro⟩, True.intro⟩, step310238⟩, True.intro⟩, step310239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310240 : Forces 13 101 13 [1,4,0,7,0,6,3,0,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310241 : Forces 13 101 13 [1,4,12,7,0,6,3,0,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step310242 : Forces 13 101 13 [1,4,0,7,12,6,3,0,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310243 : Forces 13 101 13 [1,4,0,7,0,6,3,12,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step381797 : Forces 13 101 14 [1,4,0,7,0,6,3,0,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step420899 : Forces 13 101 15 [1,4,13,7,0,6,3,0,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step420900 : Forces 13 101 15 [1,4,13,7,14,6,3,0,12,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step420901 : Forces 13 101 15 [1,4,13,7,0,6,3,14,12,11,8,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step381798 : Forces 13 101 14 [1,4,13,7,0,6,3,0,12,11,8,2] [] Required := by
  refine splitGap ?_ step420899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420900⟩, True.intro⟩, True.intro⟩, step420901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381799 : Forces 13 101 14 [1,4,0,7,13,6,3,0,12,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step420902 : Forces 13 101 15 [1,4,0,7,0,6,3,13,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420903 : Forces 13 101 15 [1,4,14,7,0,6,3,13,12,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step420904 : Forces 13 101 15 [1,4,0,7,14,6,3,13,12,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step381800 : Forces 13 101 14 [1,4,0,7,0,6,3,13,12,11,8,2] [] Required := by
  refine splitGap ?_ step420902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420903⟩, True.intro⟩, step420904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310244 : Forces 13 101 13 [1,4,0,7,0,6,3,0,12,11,8,2] [] Required := by
  refine splitGap ?_ step381797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381798⟩, True.intro⟩, step381799⟩, True.intro⟩, True.intro⟩, step381800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217247 : Forces 13 101 12 [1,4,0,7,0,6,3,0,0,11,8,2] [] Required := by
  refine splitGap ?_ step310240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310241⟩, True.intro⟩, step310242⟩, True.intro⟩, True.intro⟩, step310243⟩, step310244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139895 : Forces 13 101 11 [1,4,0,7,0,6,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step217242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217243⟩, True.intro⟩, step217244⟩, True.intro⟩, True.intro⟩, step217245⟩, step217246⟩, step217247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79460 : Forces 13 101 10 [1,4,0,7,0,6,3,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139895
  decide +kernel

theorem step37781 : Forces 13 101 9 [1,4,0,7,0,6,3,0,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step79460
  decide +kernel

theorem step16932 : Forces 13 101 8 [1,4,0,7,0,6,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37776⟩, True.intro⟩, step37777⟩, True.intro⟩, True.intro⟩, step37778⟩, step37779⟩, step37780⟩, step37781⟩, True.intro⟩
  decide +kernel

theorem step37782 : Forces 13 101 9 [1,4,0,0,7,6,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step37783 : Forces 13 101 9 [1,4,8,0,7,6,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step37784 : Forces 13 101 9 [1,4,0,8,7,6,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step37785 : Forces 13 101 9 [1,4,0,0,7,6,3,8,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x32cae5250252712930f24418820c2),(667,p 0x32c9294891c318818c2)] ?_
  decide +kernel

theorem step139896 : Forces 13 101 11 [1,4,0,0,7,6,3,0,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step139897 : Forces 13 101 11 [1,4,10,0,7,6,3,0,8,0,0,2] [] Required := by
  refine priced 10007 [(303,p 0x32c98a499310718830a41499041872083902),(152,p 0x32c98a497290714830941478e41872083902),(1818,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step139898 : Forces 13 101 11 [1,4,0,10,7,6,3,0,8,0,0,2] [] Required := by
  refine priced 10006 [(182,p 0x32c98a499310718830c41452083c718838c2),(485,p 0x32c98a49529071283094144a083c718838c2)] ?_
  decide +kernel

theorem step139899 : Forces 13 101 11 [1,4,0,0,7,6,3,10,8,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step139900 : Forces 13 101 11 [1,4,0,0,7,6,3,0,8,10,0,2] [] Required := by
  refine priced 9999 [(476,p 0x3262d4316932620e29061482913c718838c2),(953,p 0x64c5a8890838b1c318818c2)] ?_
  decide +kernel

theorem step217248 : Forces 13 101 12 [1,4,0,0,7,6,3,0,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step217249 : Forces 13 101 12 [1,4,11,0,7,6,3,0,8,0,10,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step217250 : Forces 13 101 12 [1,4,0,11,7,6,3,0,8,0,10,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a499290712830941442083c618830c2),(2308,p 0x5294)] ?_
  decide +kernel

theorem step217251 : Forces 13 101 12 [1,4,0,0,7,6,3,11,8,0,10,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520628e294614a2912c518828c2),(238,p 0x3262922d4814a38f2c518828c2),(1191,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step217252 : Forces 13 101 12 [1,4,0,0,7,6,3,0,8,11,10,2] [] Required := by
  refine priced 9999 [(476,p 0x32620e29061482913c718838c2),(953,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step139901 : Forces 13 101 11 [1,4,0,0,7,6,3,0,8,0,10,2] [] Required := by
  refine splitGap ?_ step217248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217249⟩, step217250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217251⟩, True.intro⟩, step217252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79461 : Forces 13 101 10 [1,4,0,0,7,6,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step139896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139897⟩, step139898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139899⟩, True.intro⟩, step139900⟩, step139901⟩, True.intro⟩
  decide +kernel

theorem step37786 : Forces 13 101 9 [1,4,0,0,7,6,3,0,8,0,0,2] [] Required := by
  refine advance 5 7 ?_ step79461
  decide +kernel

theorem step37787 : Forces 13 101 9 [1,4,0,0,7,6,3,0,0,8,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step217253 : Forces 13 101 12 [1,4,0,0,7,6,3,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step217254 : Forces 13 101 12 [1,4,11,0,7,6,3,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step217255 : Forces 13 101 12 [1,4,0,11,7,6,3,0,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x6554c841c420c24318818c2)] ?_
  decide +kernel

theorem step217256 : Forces 13 101 12 [1,4,0,0,7,6,3,11,0,0,8,2] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0624e31261892933c618830c2),(1191,p 0x653252812938d24318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step310245 : Forces 13 101 13 [1,4,0,0,7,6,3,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310246 : Forces 13 101 13 [1,4,12,0,7,6,3,0,11,0,8,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step310247 : Forces 13 101 13 [1,4,0,12,7,6,3,0,11,0,8,2] [] Required := by
  refine priced 10005 [(381,p 0xc98a499310714830a4144a083c718838c2),(286,p 0xc98a495290712830941442083c718838c2),(2381,p 0x5294)] ?_
  decide +kernel

theorem step310248 : Forces 13 101 13 [1,4,0,0,7,6,3,12,11,0,8,2] [] Required := by
  refine priced 10008 [(455,p 0xc98a48c520628e314614a2933c718838c2),(909,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step310249 : Forces 13 101 13 [1,4,0,0,7,6,3,0,11,12,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x11210710830b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step217257 : Forces 13 101 12 [1,4,0,0,7,6,3,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step310245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310246⟩, step310247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310248⟩, True.intro⟩, step310249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217258 : Forces 13 101 12 [1,4,0,0,7,6,3,0,0,11,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step139902 : Forces 13 101 11 [1,4,0,0,7,6,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step217253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217254⟩, step217255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217256⟩, step217257⟩, step217258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79462 : Forces 13 101 10 [1,4,0,0,7,6,3,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139902
  decide +kernel

theorem step37788 : Forces 13 101 9 [1,4,0,0,7,6,3,0,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step79462
  decide +kernel

theorem step16933 : Forces 13 101 8 [1,4,0,0,7,6,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37783⟩, step37784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37785⟩, step37786⟩, step37787⟩, step37788⟩, True.intro⟩
  decide +kernel

theorem step16934 : Forces 13 101 8 [1,4,0,0,0,6,3,7,0,0,0,2] [] Required := by
  refine priced 10004 [(62,p 0xcb2c98940c49c624c55344718838c2),(432,p 0xcb2c94940a49c4a4c44f24418820c2),(741,p 0x6595494a04a4e44b24418820c2),(493,p 0x6595494a04a4e3cb24318818c2),(618,p 0x64a5282108)] ?_
  decide +kernel

end Pure13L101

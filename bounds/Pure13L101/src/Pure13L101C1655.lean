import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42858 : Forces 13 101 9 [1,0,0,6,0,0,4,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step151567 : Forces 13 101 11 [1,8,0,6,0,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step325920 : Forces 13 101 13 [1,8,10,6,0,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step325921 : Forces 13 101 13 [1,8,10,6,12,0,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325922 : Forces 13 101 13 [1,8,10,6,0,12,4,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step325923 : Forces 13 101 13 [1,8,10,6,0,0,4,7,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325924 : Forces 13 101 13 [1,8,10,6,0,0,4,7,0,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step231517 : Forces 13 101 12 [1,8,10,6,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step325920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325921⟩, step325922⟩, True.intro⟩, True.intro⟩, step325923⟩, step325924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151568 : Forces 13 101 11 [1,8,10,6,0,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231517
  decide +kernel

theorem step325925 : Forces 13 101 13 [1,8,0,6,10,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392241 : Forces 13 101 14 [1,8,12,6,10,0,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392242 : Forces 13 101 14 [1,8,12,6,10,13,4,7,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step392243 : Forces 13 101 14 [1,8,12,6,10,0,4,7,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392244 : Forces 13 101 14 [1,8,12,6,10,0,4,7,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325926 : Forces 13 101 13 [1,8,12,6,10,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392242⟩, True.intro⟩, True.intro⟩, step392243⟩, step392244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325927 : Forces 13 101 13 [1,8,0,6,10,12,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step392245 : Forces 13 101 14 [1,8,0,6,10,0,4,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392246 : Forces 13 101 14 [1,8,13,6,10,0,4,7,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392247 : Forces 13 101 14 [1,8,0,6,10,13,4,7,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step392248 : Forces 13 101 14 [1,8,0,6,10,0,4,7,12,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step325928 : Forces 13 101 13 [1,8,0,6,10,0,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step392245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392246⟩, True.intro⟩, True.intro⟩, step392247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392249 : Forces 13 101 14 [1,8,0,6,10,0,4,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step427158 : Forces 13 101 15 [1,8,13,6,10,0,4,7,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427159 : Forces 13 101 15 [1,8,13,6,10,14,4,7,0,12,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step427160 : Forces 13 101 15 [1,8,13,6,10,0,4,7,14,12,3,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step392250 : Forces 13 101 14 [1,8,13,6,10,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step427158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427159⟩, True.intro⟩, True.intro⟩, step427160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392251 : Forces 13 101 14 [1,8,0,6,10,13,4,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392252 : Forces 13 101 14 [1,8,0,6,10,0,4,7,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step325929 : Forces 13 101 13 [1,8,0,6,10,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step392249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392250⟩, True.intro⟩, True.intro⟩, step392251⟩, True.intro⟩, True.intro⟩, step392252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231518 : Forces 13 101 12 [1,8,0,6,10,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step325925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325926⟩, True.intro⟩, True.intro⟩, step325927⟩, True.intro⟩, True.intro⟩, step325928⟩, step325929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151569 : Forces 13 101 11 [1,8,0,6,10,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231518
  decide +kernel

theorem step325930 : Forces 13 101 13 [1,8,0,6,0,10,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step325931 : Forces 13 101 13 [1,8,12,6,0,10,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392253 : Forces 13 101 14 [1,8,0,6,12,10,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392254 : Forces 13 101 14 [1,8,13,6,12,10,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442581 : Forces 13 101 16 [1,8,0,6,12,10,4,7,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442582 : Forces 13 101 16 [1,8,15,6,12,10,4,7,13,0,3,2] [] Required := by
  refine collision 0 3 6 9 24 ?_
  decide +kernel

theorem step442583 : Forces 13 101 16 [1,8,0,6,12,10,4,7,13,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step427161 : Forces 13 101 15 [1,8,0,6,12,10,4,7,13,0,3,2] [] Required := by
  refine splitGap ?_ step442581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392255 : Forces 13 101 14 [1,8,0,6,12,10,4,7,13,0,3,2] [] Required := by
  refine advance 5 7 ?_ step427161
  decide +kernel

theorem step392256 : Forces 13 101 14 [1,8,0,6,12,10,4,7,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325932 : Forces 13 101 13 [1,8,0,6,12,10,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392255⟩, step392256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392257 : Forces 13 101 14 [1,8,0,6,0,10,4,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392258 : Forces 13 101 14 [1,8,13,6,0,10,4,7,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392259 : Forces 13 101 14 [1,8,0,6,13,10,4,7,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step392260 : Forces 13 101 14 [1,8,0,6,0,10,4,7,12,13,3,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step325933 : Forces 13 101 13 [1,8,0,6,0,10,4,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step392257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392258⟩, True.intro⟩, step392259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392261 : Forces 13 101 14 [1,8,0,6,0,10,4,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step392262 : Forces 13 101 14 [1,8,13,6,0,10,4,7,0,12,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step448718 : Forces 13 101 17 [1,8,0,6,13,10,4,7,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450847 : Forces 13 101 19 [1,8,16,6,13,10,4,7,0,12,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450848 : Forces 13 101 19 [1,8,16,6,13,10,4,7,18,12,3,2] [] Required := by
  refine collision 2 5 8 12 35 ?_
  decide +kernel

theorem step450391 : Forces 13 101 18 [1,8,16,6,13,10,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step450847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448719 : Forces 13 101 17 [1,8,16,6,13,10,4,7,0,12,3,2] [] Required := by
  refine advance 9 12 ?_ step450391
  decide +kernel

theorem step448720 : Forces 13 101 17 [1,8,0,6,13,10,4,7,16,12,3,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step442584 : Forces 13 101 16 [1,8,0,6,13,10,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step448718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427162 : Forces 13 101 15 [1,8,0,6,13,10,4,7,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442584
  decide +kernel

theorem step392263 : Forces 13 101 14 [1,8,0,6,13,10,4,7,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step427162
  decide +kernel

theorem step392264 : Forces 13 101 14 [1,8,0,6,0,10,4,7,13,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step325934 : Forces 13 101 13 [1,8,0,6,0,10,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step392261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392262⟩, True.intro⟩, step392263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231519 : Forces 13 101 12 [1,8,0,6,0,10,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step325930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325931⟩, True.intro⟩, step325932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325933⟩, step325934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151570 : Forces 13 101 11 [1,8,0,6,0,10,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231519
  decide +kernel

theorem step325935 : Forces 13 101 13 [1,8,0,6,0,0,4,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step325936 : Forces 13 101 13 [1,8,12,6,0,0,4,7,10,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step392265 : Forces 13 101 14 [1,8,0,6,12,0,4,7,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392266 : Forces 13 101 14 [1,8,13,6,12,0,4,7,10,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step392267 : Forces 13 101 14 [1,8,0,6,12,13,4,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step392268 : Forces 13 101 14 [1,8,0,6,12,0,4,7,10,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325937 : Forces 13 101 13 [1,8,0,6,12,0,4,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step392265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392266⟩, True.intro⟩, True.intro⟩, step392267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392269 : Forces 13 101 14 [1,8,0,6,0,12,4,7,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392270 : Forces 13 101 14 [1,8,13,6,0,12,4,7,10,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step427163 : Forces 13 101 15 [1,8,0,6,13,12,4,7,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427164 : Forces 13 101 15 [1,8,14,6,13,12,4,7,10,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step427165 : Forces 13 101 15 [1,8,0,6,13,12,4,7,10,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step392271 : Forces 13 101 14 [1,8,0,6,13,12,4,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step427163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392272 : Forces 13 101 14 [1,8,0,6,0,12,4,7,10,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step325938 : Forces 13 101 13 [1,8,0,6,0,12,4,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step392269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392270⟩, True.intro⟩, step392271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325939 : Forces 13 101 13 [1,8,0,6,0,0,4,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231520 : Forces 13 101 12 [1,8,0,6,0,0,4,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step325935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325936⟩, True.intro⟩, step325937⟩, step325938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151571 : Forces 13 101 11 [1,8,0,6,0,0,4,7,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231520
  decide +kernel

theorem step325940 : Forces 13 101 13 [1,8,0,6,0,0,4,7,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step427166 : Forces 13 101 15 [1,8,12,6,0,0,4,7,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step427167 : Forces 13 101 15 [1,8,12,6,14,0,4,7,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step427168 : Forces 13 101 15 [1,8,12,6,0,14,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step427169 : Forces 13 101 15 [1,8,12,6,0,0,4,7,14,10,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step392273 : Forces 13 101 14 [1,8,12,6,0,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step427166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427167⟩, step427168⟩, True.intro⟩, True.intro⟩, step427169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325941 : Forces 13 101 13 [1,8,12,6,0,0,4,7,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392273
  decide +kernel

theorem step427170 : Forces 13 101 15 [1,8,0,6,12,0,4,7,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448721 : Forces 13 101 17 [1,8,14,6,12,0,4,7,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448722 : Forces 13 101 17 [1,8,14,6,12,16,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step448723 : Forces 13 101 17 [1,8,14,6,12,0,4,7,16,10,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step442585 : Forces 13 101 16 [1,8,14,6,12,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step448721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448722⟩, True.intro⟩, True.intro⟩, step448723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427171 : Forces 13 101 15 [1,8,14,6,12,0,4,7,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442585
  decide +kernel

theorem step427172 : Forces 13 101 15 [1,8,0,6,12,14,4,7,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step427173 : Forces 13 101 15 [1,8,0,6,12,0,4,7,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step392274 : Forces 13 101 14 [1,8,0,6,12,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step427170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427171⟩, True.intro⟩, True.intro⟩, step427172⟩, True.intro⟩, True.intro⟩, step427173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325942 : Forces 13 101 13 [1,8,0,6,12,0,4,7,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392274
  decide +kernel

theorem step325943 : Forces 13 101 13 [1,8,0,6,0,12,4,7,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step325944 : Forces 13 101 13 [1,8,0,6,0,0,4,7,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step231521 : Forces 13 101 12 [1,8,0,6,0,0,4,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step325940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325941⟩, True.intro⟩, step325942⟩, step325943⟩, True.intro⟩, True.intro⟩, step325944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151572 : Forces 13 101 11 [1,8,0,6,0,0,4,7,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step231521
  decide +kernel

theorem step88965 : Forces 13 101 10 [1,8,0,6,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151568⟩, True.intro⟩, step151569⟩, step151570⟩, True.intro⟩, True.intro⟩, step151571⟩, step151572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42859 : Forces 13 101 9 [1,8,0,6,0,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88965
  decide +kernel

theorem step88966 : Forces 13 101 10 [1,0,8,6,0,0,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step88967 : Forces 13 101 10 [1,9,8,6,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step151573 : Forces 13 101 11 [1,0,8,6,9,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151574 : Forces 13 101 11 [1,10,8,6,9,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151575 : Forces 13 101 11 [1,0,8,6,9,10,4,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151576 : Forces 13 101 11 [1,0,8,6,9,0,4,7,10,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151577 : Forces 13 101 11 [1,0,8,6,9,0,4,7,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step88968 : Forces 13 101 10 [1,0,8,6,9,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151575⟩, True.intro⟩, True.intro⟩, step151576⟩, step151577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151578 : Forces 13 101 11 [1,0,8,6,0,9,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151579 : Forces 13 101 11 [1,10,8,6,0,9,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151580 : Forces 13 101 11 [1,0,8,6,10,9,4,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151581 : Forces 13 101 11 [1,0,8,6,0,9,4,7,10,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xc98a48c520628e29462641481ca3162882),(527,p 0xc98a48f18a4122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step151582 : Forces 13 101 11 [1,0,8,6,0,9,4,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88969 : Forces 13 101 10 [1,0,8,6,0,9,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151579⟩, True.intro⟩, True.intro⟩, step151580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151581⟩, step151582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151583 : Forces 13 101 11 [1,0,8,6,0,0,4,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step151584 : Forces 13 101 11 [1,10,8,6,0,0,4,7,9,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151585 : Forces 13 101 11 [1,0,8,6,10,0,4,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step151586 : Forces 13 101 11 [1,0,8,6,0,10,4,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151587 : Forces 13 101 11 [1,0,8,6,0,0,4,7,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step88970 : Forces 13 101 10 [1,0,8,6,0,0,4,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step151583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151584⟩, True.intro⟩, True.intro⟩, step151585⟩, step151586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88971 : Forces 13 101 10 [1,0,8,6,0,0,4,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42860 : Forces 13 101 9 [1,0,8,6,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88967⟩, True.intro⟩, True.intro⟩, step88968⟩, step88969⟩, True.intro⟩, True.intro⟩, step88970⟩, step88971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88972 : Forces 13 101 10 [1,0,0,6,8,0,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step325945 : Forces 13 101 13 [1,9,0,6,8,0,4,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392275 : Forces 13 101 14 [1,9,12,6,8,0,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392276 : Forces 13 101 14 [1,9,12,6,8,13,4,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step442586 : Forces 13 101 16 [1,9,12,6,8,0,4,7,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442587 : Forces 13 101 16 [1,9,12,6,8,15,4,7,13,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step442588 : Forces 13 101 16 [1,9,12,6,8,0,4,7,13,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step427174 : Forces 13 101 15 [1,9,12,6,8,0,4,7,13,0,3,2] [] Required := by
  refine splitGap ?_ step442586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392277 : Forces 13 101 14 [1,9,12,6,8,0,4,7,13,0,3,2] [] Required := by
  refine advance 3 5 ?_ step427174
  decide +kernel

theorem step392278 : Forces 13 101 14 [1,9,12,6,8,0,4,7,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325946 : Forces 13 101 13 [1,9,12,6,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392276⟩, True.intro⟩, True.intro⟩, step392277⟩, step392278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392279 : Forces 13 101 14 [1,9,0,6,8,12,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392280 : Forces 13 101 14 [1,9,13,6,8,12,4,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step392281 : Forces 13 101 14 [1,9,0,6,8,12,4,7,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step392282 : Forces 13 101 14 [1,9,0,6,8,12,4,7,0,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step325947 : Forces 13 101 13 [1,9,0,6,8,12,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392281⟩, step392282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325948 : Forces 13 101 13 [1,9,0,6,8,0,4,7,12,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step392283 : Forces 13 101 14 [1,9,0,6,8,0,4,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448724 : Forces 13 101 17 [1,9,13,6,8,0,4,7,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448725 : Forces 13 101 17 [1,9,13,6,8,16,4,7,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step448726 : Forces 13 101 17 [1,9,13,6,8,0,4,7,16,12,3,2] [] Required := by
  refine collision 1 4 8 10 28 ?_
  decide +kernel

theorem step442589 : Forces 13 101 16 [1,9,13,6,8,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step448724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448725⟩, True.intro⟩, True.intro⟩, step448726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427175 : Forces 13 101 15 [1,9,13,6,8,0,4,7,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442589
  decide +kernel

theorem step392284 : Forces 13 101 14 [1,9,13,6,8,0,4,7,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step427175
  decide +kernel

theorem step392285 : Forces 13 101 14 [1,9,0,6,8,13,4,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392286 : Forces 13 101 14 [1,9,0,6,8,0,4,7,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step325949 : Forces 13 101 13 [1,9,0,6,8,0,4,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step392283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392284⟩, True.intro⟩, True.intro⟩, step392285⟩, True.intro⟩, True.intro⟩, step392286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231522 : Forces 13 101 12 [1,9,0,6,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step325945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325946⟩, True.intro⟩, True.intro⟩, step325947⟩, True.intro⟩, True.intro⟩, step325948⟩, step325949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151588 : Forces 13 101 11 [1,9,0,6,8,0,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231522
  decide +kernel

theorem step88973 : Forces 13 101 10 [1,9,0,6,8,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151588
  decide +kernel

theorem step151589 : Forces 13 101 11 [1,0,9,6,8,0,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151590 : Forces 13 101 11 [1,10,9,6,8,0,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151591 : Forces 13 101 11 [1,0,9,6,8,10,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step151592 : Forces 13 101 11 [1,0,9,6,8,0,4,7,10,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151593 : Forces 13 101 11 [1,0,9,6,8,0,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88974 : Forces 13 101 10 [1,0,9,6,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151591⟩, True.intro⟩, True.intro⟩, step151592⟩, step151593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88975 : Forces 13 101 10 [1,0,0,6,8,9,4,7,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step88976 : Forces 13 101 10 [1,0,0,6,8,0,4,7,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step88977 : Forces 13 101 10 [1,0,0,6,8,0,4,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42861 : Forces 13 101 9 [1,0,0,6,8,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88973⟩, step88974⟩, True.intro⟩, True.intro⟩, step88975⟩, True.intro⟩, True.intro⟩, step88976⟩, step88977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88978 : Forces 13 101 10 [1,0,0,6,0,8,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step392287 : Forces 13 101 14 [1,9,0,6,0,8,4,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step392288 : Forces 13 101 14 [1,9,13,6,0,8,4,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step392289 : Forces 13 101 14 [1,9,0,6,13,8,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step427176 : Forces 13 101 15 [1,9,0,6,0,8,4,7,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427177 : Forces 13 101 15 [1,9,14,6,0,8,4,7,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step427178 : Forces 13 101 15 [1,9,0,6,14,8,4,7,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step427179 : Forces 13 101 15 [1,9,0,6,0,8,4,7,13,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392290 : Forces 13 101 14 [1,9,0,6,0,8,4,7,13,0,3,2] [] Required := by
  refine splitGap ?_ step427176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427177⟩, True.intro⟩, step427178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427180 : Forces 13 101 15 [1,9,0,6,0,8,4,7,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step442590 : Forces 13 101 16 [1,9,14,6,0,8,4,7,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442591 : Forces 13 101 16 [1,9,14,6,15,8,4,7,0,13,3,2] [] Required := by
  refine collision 1 3 4 6 23 ?_
  decide +kernel

theorem step450392 : Forces 13 101 18 [1,9,14,6,0,8,4,7,15,13,3,2] [17] Required := by
  refine priced 18 [(1,p 0x111ca40a51852882942),(1,p 0x1e3148),(1,p 0x1a2948)] ?_
  decide +kernel

theorem step450393 : Forces 13 101 18 [1,9,14,6,17,8,4,7,15,13,3,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step448727 : Forces 13 101 17 [1,9,14,6,0,8,4,7,15,13,3,2] [] Required := by
  refine splitGap ?_ step450392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442592 : Forces 13 101 16 [1,9,14,6,0,8,4,7,15,13,3,2] [] Required := by
  refine advance 9 11 ?_ step448727
  decide +kernel

theorem step427181 : Forces 13 101 15 [1,9,14,6,0,8,4,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step442590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442593 : Forces 13 101 16 [1,9,0,6,14,8,4,7,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450394 : Forces 13 101 18 [1,9,15,6,14,8,4,7,0,13,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450395 : Forces 13 101 18 [1,9,15,6,14,8,4,7,17,13,3,2] [] Required := by
  refine collision 2 5 8 12 35 ?_
  decide +kernel

theorem step448728 : Forces 13 101 17 [1,9,15,6,14,8,4,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step450394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442594 : Forces 13 101 16 [1,9,15,6,14,8,4,7,0,13,3,2] [] Required := by
  refine advance 9 11 ?_ step448728
  decide +kernel

theorem step442595 : Forces 13 101 16 [1,9,0,6,14,8,4,7,15,13,3,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step427182 : Forces 13 101 15 [1,9,0,6,14,8,4,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step442593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427183 : Forces 13 101 15 [1,9,0,6,0,8,4,7,14,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x2241482c418820c2)] ?_
  decide +kernel

theorem step392291 : Forces 13 101 14 [1,9,0,6,0,8,4,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step427180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427181⟩, True.intro⟩, step427182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325950 : Forces 13 101 13 [1,9,0,6,0,8,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step392287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392288⟩, True.intro⟩, step392289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392290⟩, step392291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231523 : Forces 13 101 12 [1,9,0,6,0,8,4,7,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325950
  decide +kernel

theorem step151594 : Forces 13 101 11 [1,9,0,6,0,8,4,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231523
  decide +kernel

theorem step88979 : Forces 13 101 10 [1,9,0,6,0,8,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151594
  decide +kernel

theorem step151595 : Forces 13 101 11 [1,0,9,6,0,8,4,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151596 : Forces 13 101 11 [1,10,9,6,0,8,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step151597 : Forces 13 101 11 [1,0,9,6,10,8,4,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151598 : Forces 13 101 11 [1,0,9,6,0,8,4,7,10,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xc98a48c520628e29462641481ca3162882),(527,p 0xc98a48f18a4122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step151599 : Forces 13 101 11 [1,0,9,6,0,8,4,7,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88980 : Forces 13 101 10 [1,0,9,6,0,8,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step151595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151596⟩, True.intro⟩, True.intro⟩, step151597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151598⟩, step151599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88981 : Forces 13 101 10 [1,0,0,6,9,8,4,7,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step88982 : Forces 13 101 10 [1,0,0,6,0,8,4,7,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88983 : Forces 13 101 10 [1,0,0,6,0,8,4,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42862 : Forces 13 101 9 [1,0,0,6,0,8,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88979⟩, step88980⟩, True.intro⟩, step88981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88982⟩, step88983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88984 : Forces 13 101 10 [1,0,0,6,0,0,4,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step325951 : Forces 13 101 13 [1,9,0,6,0,0,4,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step392292 : Forces 13 101 14 [1,9,12,6,0,0,4,7,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step392293 : Forces 13 101 14 [1,9,12,6,13,0,4,7,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step427184 : Forces 13 101 15 [1,9,12,6,0,13,4,7,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427185 : Forces 13 101 15 [1,9,12,6,14,13,4,7,8,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step427186 : Forces 13 101 15 [1,9,12,6,0,13,4,7,8,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step392294 : Forces 13 101 14 [1,9,12,6,0,13,4,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step427184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392295 : Forces 13 101 14 [1,9,12,6,0,0,4,7,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325952 : Forces 13 101 13 [1,9,12,6,0,0,4,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step392292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392293⟩, step392294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325953 : Forces 13 101 13 [1,9,0,6,12,0,4,7,8,0,3,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step325954 : Forces 13 101 13 [1,9,0,6,0,12,4,7,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5246290314726414834518828c2),(166,p 0x64c524629031472239482c418820c2)] ?_
  decide +kernel

theorem step325955 : Forces 13 101 13 [1,9,0,6,0,0,4,7,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step231524 : Forces 13 101 12 [1,9,0,6,0,0,4,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step325951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325952⟩, True.intro⟩, step325953⟩, step325954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151600 : Forces 13 101 11 [1,9,0,6,0,0,4,7,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step231524
  decide +kernel

theorem step88985 : Forces 13 101 10 [1,9,0,6,0,0,4,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151600
  decide +kernel

theorem step88986 : Forces 13 101 10 [1,0,9,6,0,0,4,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step88987 : Forces 13 101 10 [1,0,0,6,9,0,4,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step88988 : Forces 13 101 10 [1,0,0,6,0,9,4,7,8,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88989 : Forces 13 101 10 [1,0,0,6,0,0,4,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x134472905962882),(1,p 0x113c62904922082),(1,p 0xf34529038e1882)] ?_
  decide +kernel

theorem step42863 : Forces 13 101 9 [1,0,0,6,0,0,4,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step88984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88985⟩, step88986⟩, True.intro⟩, step88987⟩, step88988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42864 : Forces 13 101 9 [1,0,0,6,0,0,4,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19258 : Forces 13 101 8 [1,0,0,6,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42859⟩, step42860⟩, True.intro⟩, step42861⟩, step42862⟩, True.intro⟩, True.intro⟩, step42863⟩, step42864⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

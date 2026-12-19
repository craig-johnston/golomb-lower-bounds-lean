import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38602 : Forces 13 101 9 [1,0,0,5,0,0,3,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step219174 : Forces 13 101 12 [1,8,0,5,0,0,3,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step312192 : Forces 13 101 13 [1,8,11,5,0,0,3,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step383243 : Forces 13 101 14 [1,8,11,5,12,0,3,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383244 : Forces 13 101 14 [1,8,11,5,12,13,3,7,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step383245 : Forces 13 101 14 [1,8,11,5,12,0,3,7,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step383246 : Forces 13 101 14 [1,8,11,5,12,0,3,7,0,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step312193 : Forces 13 101 13 [1,8,11,5,12,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step383243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383244⟩, True.intro⟩, True.intro⟩, step383245⟩, step383246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312194 : Forces 13 101 13 [1,8,11,5,0,12,3,7,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x194c94a04a4e3c62902946),(2500,p 0xca64a502527162948)] ?_
  decide +kernel

theorem step312195 : Forces 13 101 13 [1,8,11,5,0,0,3,7,12,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312196 : Forces 13 101 13 [1,8,11,5,0,0,3,7,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step219175 : Forces 13 101 12 [1,8,11,5,0,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step312192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312193⟩, step312194⟩, True.intro⟩, True.intro⟩, step312195⟩, step312196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312197 : Forces 13 101 13 [1,8,0,5,11,0,3,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383247 : Forces 13 101 14 [1,8,12,5,11,0,3,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383248 : Forces 13 101 14 [1,8,12,5,11,13,3,7,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step383249 : Forces 13 101 14 [1,8,12,5,11,0,3,7,13,0,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step383250 : Forces 13 101 14 [1,8,12,5,11,0,3,7,0,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step312198 : Forces 13 101 13 [1,8,12,5,11,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step383247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383248⟩, True.intro⟩, True.intro⟩, step383249⟩, step383250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383251 : Forces 13 101 14 [1,8,0,5,11,12,3,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383252 : Forces 13 101 14 [1,8,13,5,11,12,3,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step383253 : Forces 13 101 14 [1,8,0,5,11,12,3,7,13,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step421651 : Forces 13 101 15 [1,8,0,5,11,12,3,7,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421652 : Forces 13 101 15 [1,8,14,5,11,12,3,7,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421653 : Forces 13 101 15 [1,8,0,5,11,12,3,7,14,13,4,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step383254 : Forces 13 101 14 [1,8,0,5,11,12,3,7,0,13,4,2] [] Required := by
  refine splitGap ?_ step421651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312199 : Forces 13 101 13 [1,8,0,5,11,12,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step383251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383253⟩, step383254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383255 : Forces 13 101 14 [1,8,0,5,11,0,3,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383256 : Forces 13 101 14 [1,8,13,5,11,0,3,7,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step383257 : Forces 13 101 14 [1,8,0,5,11,13,3,7,12,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step383258 : Forces 13 101 14 [1,8,0,5,11,0,3,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step312200 : Forces 13 101 13 [1,8,0,5,11,0,3,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step383255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383256⟩, True.intro⟩, True.intro⟩, step383257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312201 : Forces 13 101 13 [1,8,0,5,11,0,3,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219176 : Forces 13 101 12 [1,8,0,5,11,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step312197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312198⟩, True.intro⟩, True.intro⟩, step312199⟩, True.intro⟩, True.intro⟩, step312200⟩, step312201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312202 : Forces 13 101 13 [1,8,0,5,0,11,3,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step312203 : Forces 13 101 13 [1,8,12,5,0,11,3,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step383259 : Forces 13 101 14 [1,8,0,5,12,11,3,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383260 : Forces 13 101 14 [1,8,13,5,12,11,3,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383261 : Forces 13 101 14 [1,8,0,5,12,11,3,7,13,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step383262 : Forces 13 101 14 [1,8,0,5,12,11,3,7,0,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step312204 : Forces 13 101 13 [1,8,0,5,12,11,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step383259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383261⟩, step383262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383263 : Forces 13 101 14 [1,8,0,5,0,11,3,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383264 : Forces 13 101 14 [1,8,13,5,0,11,3,7,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step383265 : Forces 13 101 14 [1,8,0,5,13,11,3,7,12,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step383266 : Forces 13 101 14 [1,8,0,5,0,11,3,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step312205 : Forces 13 101 13 [1,8,0,5,0,11,3,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step383263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383264⟩, True.intro⟩, step383265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383267 : Forces 13 101 14 [1,8,0,5,0,11,3,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383268 : Forces 13 101 14 [1,8,13,5,0,11,3,7,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step383269 : Forces 13 101 14 [1,8,0,5,13,11,3,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step383270 : Forces 13 101 14 [1,8,0,5,0,11,3,7,13,12,4,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step312206 : Forces 13 101 13 [1,8,0,5,0,11,3,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step383267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383268⟩, True.intro⟩, step383269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219177 : Forces 13 101 12 [1,8,0,5,0,11,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step312202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312203⟩, True.intro⟩, step312204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312205⟩, step312206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312207 : Forces 13 101 13 [1,8,0,5,0,0,3,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step312208 : Forces 13 101 13 [1,8,12,5,0,0,3,7,11,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step312209 : Forces 13 101 13 [1,8,0,5,12,0,3,7,11,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step383271 : Forces 13 101 14 [1,8,0,5,0,12,3,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383272 : Forces 13 101 14 [1,8,13,5,0,12,3,7,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step383273 : Forces 13 101 14 [1,8,0,5,13,12,3,7,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step383274 : Forces 13 101 14 [1,8,0,5,0,12,3,7,11,13,4,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step312210 : Forces 13 101 13 [1,8,0,5,0,12,3,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step383271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383272⟩, True.intro⟩, step383273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312211 : Forces 13 101 13 [1,8,0,5,0,0,3,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step219178 : Forces 13 101 12 [1,8,0,5,0,0,3,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step312207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312208⟩, True.intro⟩, step312209⟩, step312210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312212 : Forces 13 101 13 [1,8,0,5,0,0,3,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step312213 : Forces 13 101 13 [1,8,12,5,0,0,3,7,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312214 : Forces 13 101 13 [1,8,0,5,12,0,3,7,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312215 : Forces 13 101 13 [1,8,0,5,0,12,3,7,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312216 : Forces 13 101 13 [1,8,0,5,0,0,3,7,12,11,4,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step219179 : Forces 13 101 12 [1,8,0,5,0,0,3,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step312212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312213⟩, True.intro⟩, step312214⟩, step312215⟩, True.intro⟩, True.intro⟩, step312216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141479 : Forces 13 101 11 [1,8,0,5,0,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step219174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219175⟩, True.intro⟩, step219176⟩, step219177⟩, True.intro⟩, True.intro⟩, step219178⟩, step219179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80899 : Forces 13 101 10 [1,8,0,5,0,0,3,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step141479
  decide +kernel

theorem step38603 : Forces 13 101 9 [1,8,0,5,0,0,3,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80899
  decide +kernel

theorem step80900 : Forces 13 101 10 [1,0,8,5,0,0,3,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step80901 : Forces 13 101 10 [1,9,8,5,0,0,3,7,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step80902 : Forces 13 101 10 [1,0,8,5,9,0,3,7,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x65525281293911cc5162882),(111,p 0x65325281293911cc5122082),(556,p 0xca64a501cc60e1882)] ?_
  decide +kernel

theorem step80903 : Forces 13 101 10 [1,0,8,5,0,9,3,7,0,0,4,2] [] Required := by
  refine priced 3334 [(98,p 0x1964c4a0624e292622414820a3162882),(98,p 0x1964c4a0624e25262241481ca3162882),(229,p 0x653252812938d14a4122082),(196,p 0x294a0a1082)] ?_
  decide +kernel

theorem step80904 : Forces 13 101 10 [1,0,8,5,0,0,3,7,9,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x19314918a40c51c9a641481ca3162882),(278,p 0x19314918a40c51c9a239481ca3162882),(555,p 0x64b52489a294814a3122082),(556,p 0x14a50f14a50e1882)] ?_
  decide +kernel

theorem step80905 : Forces 13 101 10 [1,0,8,5,0,0,3,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38604 : Forces 13 101 9 [1,0,8,5,0,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step80900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80901⟩, True.intro⟩, True.intro⟩, step80902⟩, step80903⟩, True.intro⟩, True.intro⟩, step80904⟩, step80905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38605 : Forces 13 101 9 [1,0,0,5,8,0,3,7,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940c49c99062883107962882),(1,p 0x32c94940949c89062883105962882),(2,p 0xa52838a1082)] ?_
  decide +kernel

theorem step80906 : Forces 13 101 10 [1,0,0,5,0,8,3,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step80907 : Forces 13 101 10 [1,9,0,5,0,8,3,7,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step80908 : Forces 13 101 10 [1,0,9,5,0,8,3,7,0,0,4,2] [] Required := by
  refine priced 3334 [(98,p 0x1964c4a0624e292622414820a3162882),(98,p 0x1964c4a0624e25262241481ca3162882),(229,p 0x653252812938d14a4122082),(196,p 0x294a0a1082)] ?_
  decide +kernel

theorem step80909 : Forces 13 101 10 [1,0,0,5,9,8,3,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step80910 : Forces 13 101 10 [1,0,0,5,0,8,3,7,9,0,4,2] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step80911 : Forces 13 101 10 [1,0,0,5,0,8,3,7,0,9,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c524c4482906922082),(3,p 0x12948629448a1082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step38606 : Forces 13 101 9 [1,0,0,5,0,8,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step80906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80907⟩, step80908⟩, True.intro⟩, step80909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80910⟩, step80911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38607 : Forces 13 101 9 [1,0,0,5,0,0,3,7,8,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step38608 : Forces 13 101 9 [1,0,0,5,0,0,3,7,0,8,4,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x3c529448a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step17359 : Forces 13 101 8 [1,0,0,5,0,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step38602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38603⟩, step38604⟩, True.intro⟩, step38605⟩, step38606⟩, True.intro⟩, True.intro⟩, step38607⟩, step38608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38609 : Forces 13 101 9 [1,0,0,5,0,0,3,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step141480 : Forces 13 101 11 [1,8,0,5,0,0,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219180 : Forces 13 101 12 [1,8,10,5,0,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step312217 : Forces 13 101 13 [1,8,10,5,11,0,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312218 : Forces 13 101 13 [1,8,10,5,11,12,3,0,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step312219 : Forces 13 101 13 [1,8,10,5,11,0,3,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step312220 : Forces 13 101 13 [1,8,10,5,11,0,3,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219181 : Forces 13 101 12 [1,8,10,5,11,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312218⟩, True.intro⟩, step312219⟩, True.intro⟩, step312220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312221 : Forces 13 101 13 [1,8,10,5,0,11,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312222 : Forces 13 101 13 [1,8,10,5,12,11,3,0,7,0,4,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step312223 : Forces 13 101 13 [1,8,10,5,0,11,3,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step312224 : Forces 13 101 13 [1,8,10,5,0,11,3,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219182 : Forces 13 101 12 [1,8,10,5,0,11,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312222⟩, True.intro⟩, True.intro⟩, step312223⟩, True.intro⟩, step312224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219183 : Forces 13 101 12 [1,8,10,5,0,0,3,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step219184 : Forces 13 101 12 [1,8,10,5,0,0,3,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step141481 : Forces 13 101 11 [1,8,10,5,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219181⟩, step219182⟩, True.intro⟩, step219183⟩, True.intro⟩, step219184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219185 : Forces 13 101 12 [1,8,0,5,10,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312225 : Forces 13 101 13 [1,8,11,5,10,0,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312226 : Forces 13 101 13 [1,8,11,5,10,12,3,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312227 : Forces 13 101 13 [1,8,11,5,10,0,3,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312228 : Forces 13 101 13 [1,8,11,5,10,0,3,0,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step219186 : Forces 13 101 12 [1,8,11,5,10,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312226⟩, True.intro⟩, step312227⟩, True.intro⟩, step312228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312229 : Forces 13 101 13 [1,8,0,5,10,11,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312230 : Forces 13 101 13 [1,8,12,5,10,11,3,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step312231 : Forces 13 101 13 [1,8,0,5,10,11,3,12,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step383275 : Forces 13 101 14 [1,8,0,5,10,11,3,0,7,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step383276 : Forces 13 101 14 [1,8,13,5,10,11,3,0,7,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step383277 : Forces 13 101 14 [1,8,0,5,10,11,3,13,7,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step312232 : Forces 13 101 13 [1,8,0,5,10,11,3,0,7,12,4,2] [] Required := by
  refine splitGap ?_ step383275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219187 : Forces 13 101 12 [1,8,0,5,10,11,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312231⟩, True.intro⟩, step312232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312233 : Forces 13 101 13 [1,8,0,5,10,0,3,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312234 : Forces 13 101 13 [1,8,12,5,10,0,3,11,7,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step312235 : Forces 13 101 13 [1,8,0,5,10,12,3,11,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312236 : Forces 13 101 13 [1,8,0,5,10,0,3,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step219188 : Forces 13 101 12 [1,8,0,5,10,0,3,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step312233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312234⟩, True.intro⟩, True.intro⟩, step312235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219189 : Forces 13 101 12 [1,8,0,5,10,0,3,0,7,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141482 : Forces 13 101 11 [1,8,0,5,10,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219186⟩, True.intro⟩, True.intro⟩, step219187⟩, True.intro⟩, step219188⟩, True.intro⟩, step219189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219190 : Forces 13 101 12 [1,8,0,5,0,10,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step312237 : Forces 13 101 13 [1,8,11,5,0,10,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312238 : Forces 13 101 13 [1,8,11,5,12,10,3,0,7,0,4,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step312239 : Forces 13 101 13 [1,8,11,5,0,10,3,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312240 : Forces 13 101 13 [1,8,11,5,0,10,3,0,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step219191 : Forces 13 101 12 [1,8,11,5,0,10,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312238⟩, True.intro⟩, True.intro⟩, step312239⟩, True.intro⟩, step312240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312241 : Forces 13 101 13 [1,8,0,5,11,10,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312242 : Forces 13 101 13 [1,8,12,5,11,10,3,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step312243 : Forces 13 101 13 [1,8,0,5,11,10,3,12,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step312244 : Forces 13 101 13 [1,8,0,5,11,10,3,0,7,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219192 : Forces 13 101 12 [1,8,0,5,11,10,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312243⟩, True.intro⟩, step312244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312245 : Forces 13 101 13 [1,8,0,5,0,10,3,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312246 : Forces 13 101 13 [1,8,12,5,0,10,3,11,7,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step312247 : Forces 13 101 13 [1,8,0,5,12,10,3,11,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step312248 : Forces 13 101 13 [1,8,0,5,0,10,3,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step219193 : Forces 13 101 12 [1,8,0,5,0,10,3,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step312245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312246⟩, True.intro⟩, step312247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312249 : Forces 13 101 13 [1,8,0,5,0,10,3,0,7,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step312250 : Forces 13 101 13 [1,8,12,5,0,10,3,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312251 : Forces 13 101 13 [1,8,0,5,12,10,3,0,7,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312252 : Forces 13 101 13 [1,8,0,5,0,10,3,12,7,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step219194 : Forces 13 101 12 [1,8,0,5,0,10,3,0,7,11,4,2] [] Required := by
  refine splitGap ?_ step312249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312250⟩, True.intro⟩, step312251⟩, True.intro⟩, True.intro⟩, step312252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141483 : Forces 13 101 11 [1,8,0,5,0,10,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219191⟩, True.intro⟩, step219192⟩, True.intro⟩, True.intro⟩, step219193⟩, True.intro⟩, step219194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219195 : Forces 13 101 12 [1,8,0,5,0,0,3,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step219196 : Forces 13 101 12 [1,8,11,5,0,0,3,10,7,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step312253 : Forces 13 101 13 [1,8,0,5,11,0,3,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312254 : Forces 13 101 13 [1,8,12,5,11,0,3,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step312255 : Forces 13 101 13 [1,8,0,5,11,12,3,10,7,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step312256 : Forces 13 101 13 [1,8,0,5,11,0,3,10,7,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219197 : Forces 13 101 12 [1,8,0,5,11,0,3,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step312253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312254⟩, True.intro⟩, True.intro⟩, step312255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312257 : Forces 13 101 13 [1,8,0,5,0,11,3,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312258 : Forces 13 101 13 [1,8,12,5,0,11,3,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step312259 : Forces 13 101 13 [1,8,0,5,12,11,3,10,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step312260 : Forces 13 101 13 [1,8,0,5,0,11,3,10,7,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step219198 : Forces 13 101 12 [1,8,0,5,0,11,3,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step312257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312258⟩, True.intro⟩, step312259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219199 : Forces 13 101 12 [1,8,0,5,0,0,3,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step141484 : Forces 13 101 11 [1,8,0,5,0,0,3,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step219195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219196⟩, True.intro⟩, step219197⟩, step219198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219200 : Forces 13 101 12 [1,8,0,5,0,0,3,0,7,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219201 : Forces 13 101 12 [1,8,11,5,0,0,3,0,7,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step219202 : Forces 13 101 12 [1,8,0,5,11,0,3,0,7,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step219203 : Forces 13 101 12 [1,8,0,5,0,11,3,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step219204 : Forces 13 101 12 [1,8,0,5,0,0,3,11,7,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step141485 : Forces 13 101 11 [1,8,0,5,0,0,3,0,7,10,4,2] [] Required := by
  refine splitGap ?_ step219200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219201⟩, True.intro⟩, step219202⟩, step219203⟩, True.intro⟩, step219204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80912 : Forces 13 101 10 [1,8,0,5,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141481⟩, True.intro⟩, step141482⟩, step141483⟩, True.intro⟩, step141484⟩, True.intro⟩, step141485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38610 : Forces 13 101 9 [1,8,0,5,0,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80912
  decide +kernel

theorem step80913 : Forces 13 101 10 [1,0,8,5,0,0,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step219205 : Forces 13 101 12 [1,9,8,5,0,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step219206 : Forces 13 101 12 [1,9,8,5,11,0,3,0,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step219207 : Forces 13 101 12 [1,9,8,5,0,11,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x3262924c941c4a0c3c52902946)] ?_
  decide +kernel

theorem step219208 : Forces 13 101 12 [1,9,8,5,0,0,3,11,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step219209 : Forces 13 101 12 [1,9,8,5,0,0,3,0,7,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141486 : Forces 13 101 11 [1,9,8,5,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219206⟩, step219207⟩, True.intro⟩, step219208⟩, True.intro⟩, step219209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80914 : Forces 13 101 10 [1,9,8,5,0,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141486
  decide +kernel

theorem step80915 : Forces 13 101 10 [1,0,8,5,9,0,3,0,7,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80916 : Forces 13 101 10 [1,0,8,5,0,9,3,0,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80917 : Forces 13 101 10 [1,0,8,5,0,0,3,9,7,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c9a641481ca3162882),(1,p 0x64a52489a294814a3122082),(1,p 0x32529244b14a4122082)] ?_
  decide +kernel

theorem step80918 : Forces 13 101 10 [1,0,8,5,0,0,3,0,7,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38611 : Forces 13 101 9 [1,0,8,5,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80914⟩, True.intro⟩, True.intro⟩, step80915⟩, step80916⟩, True.intro⟩, step80917⟩, True.intro⟩, step80918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80919 : Forces 13 101 10 [1,0,0,5,8,0,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step219210 : Forces 13 101 12 [1,9,0,5,8,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219211 : Forces 13 101 12 [1,9,11,5,8,0,3,0,7,0,4,2] [] Required := by
  refine priced 10004 [(313,p 0x32629264c41c99262883103986),(312,p 0x1931492a520e4473143988),(625,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step219212 : Forces 13 101 12 [1,9,0,5,8,11,3,0,7,0,4,2] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c518828c2),(973,p 0x3262924c941c420c2c418820c2),(108,p 0x64c524992838841820c6)] ?_
  decide +kernel

theorem step219213 : Forces 13 101 12 [1,9,0,5,8,0,3,11,7,0,4,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931449883c518828c2),(416,p 0xc98a48c520628e4c8314398834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step312261 : Forces 13 101 13 [1,9,0,5,8,0,3,0,7,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312262 : Forces 13 101 13 [1,9,12,5,8,0,3,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312263 : Forces 13 101 13 [1,9,0,5,8,12,3,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312264 : Forces 13 101 13 [1,9,0,5,8,0,3,12,7,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step219214 : Forces 13 101 12 [1,9,0,5,8,0,3,0,7,11,4,2] [] Required := by
  refine splitGap ?_ step312261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312262⟩, True.intro⟩, True.intro⟩, step312263⟩, True.intro⟩, step312264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141487 : Forces 13 101 11 [1,9,0,5,8,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219211⟩, True.intro⟩, True.intro⟩, step219212⟩, True.intro⟩, step219213⟩, True.intro⟩, step219214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80920 : Forces 13 101 10 [1,9,0,5,8,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141487
  decide +kernel

theorem step80921 : Forces 13 101 10 [1,0,9,5,8,0,3,0,7,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80922 : Forces 13 101 10 [1,0,0,5,8,9,3,0,7,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e310614828941079e3882),(4,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step80923 : Forces 13 101 10 [1,0,0,5,8,0,3,9,7,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c99262883107962882),(277,p 0x19314918a40c51c99062883105962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step80924 : Forces 13 101 10 [1,0,0,5,8,0,3,0,7,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step38612 : Forces 13 101 9 [1,0,0,5,8,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80920⟩, step80921⟩, True.intro⟩, True.intro⟩, step80922⟩, True.intro⟩, step80923⟩, True.intro⟩, step80924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38613 : Forces 13 101 9 [1,0,0,5,0,8,3,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step38614 : Forces 13 101 9 [1,0,0,5,0,0,3,8,7,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step38615 : Forces 13 101 9 [1,0,0,5,0,0,3,0,7,8,4,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step17360 : Forces 13 101 8 [1,0,0,5,0,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step38609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38610⟩, step38611⟩, True.intro⟩, step38612⟩, step38613⟩, True.intro⟩, step38614⟩, True.intro⟩, step38615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38616 : Forces 13 101 9 [1,0,0,5,0,0,3,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step141488 : Forces 13 101 11 [1,8,0,5,0,0,3,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step141489 : Forces 13 101 11 [1,8,10,5,0,0,3,0,0,7,4,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c7962948)] ?_
  decide +kernel

theorem step312265 : Forces 13 101 13 [1,8,0,5,10,0,3,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312266 : Forces 13 101 13 [1,8,12,5,10,0,3,0,0,7,4,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step312267 : Forces 13 101 13 [1,8,0,5,10,12,3,0,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312268 : Forces 13 101 13 [1,8,0,5,10,0,3,12,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step421654 : Forces 13 101 15 [1,8,0,5,10,0,3,0,12,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step421655 : Forces 13 101 15 [1,8,14,5,10,0,3,0,12,7,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step447536 : Forces 13 101 17 [1,8,0,5,10,14,3,0,12,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step447537 : Forces 13 101 17 [1,8,16,5,10,14,3,0,12,7,4,2] [] Required := by
  refine collision 0 3 8 12 25 ?_
  decide +kernel

theorem step447538 : Forces 13 101 17 [1,8,0,5,10,14,3,16,12,7,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step440023 : Forces 13 101 16 [1,8,0,5,10,14,3,0,12,7,4,2] [] Required := by
  refine splitGap ?_ step447536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421656 : Forces 13 101 15 [1,8,0,5,10,14,3,0,12,7,4,2] [] Required := by
  refine advance 3 5 ?_ step440023
  decide +kernel

theorem step421657 : Forces 13 101 15 [1,8,0,5,10,0,3,14,12,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step383278 : Forces 13 101 14 [1,8,0,5,10,0,3,0,12,7,4,2] [] Required := by
  refine splitGap ?_ step421654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421655⟩, True.intro⟩, True.intro⟩, step421656⟩, True.intro⟩, step421657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312269 : Forces 13 101 13 [1,8,0,5,10,0,3,0,12,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383278
  decide +kernel

theorem step219215 : Forces 13 101 12 [1,8,0,5,10,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step312265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312266⟩, True.intro⟩, True.intro⟩, step312267⟩, True.intro⟩, step312268⟩, step312269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141490 : Forces 13 101 11 [1,8,0,5,10,0,3,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step219215
  decide +kernel

theorem step141491 : Forces 13 101 11 [1,8,0,5,0,10,3,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step141492 : Forces 13 101 11 [1,8,0,5,0,0,3,10,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step312270 : Forces 13 101 13 [1,8,0,5,0,0,3,0,10,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step312271 : Forces 13 101 13 [1,8,12,5,0,0,3,0,10,7,4,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step312272 : Forces 13 101 13 [1,8,0,5,12,0,3,0,10,7,4,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step421658 : Forces 13 101 15 [1,8,0,5,0,12,3,0,10,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step421659 : Forces 13 101 15 [1,8,14,5,0,12,3,0,10,7,4,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step447539 : Forces 13 101 17 [1,8,0,5,14,12,3,0,10,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step447540 : Forces 13 101 17 [1,8,16,5,14,12,3,0,10,7,4,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step447541 : Forces 13 101 17 [1,8,0,5,14,12,3,16,10,7,4,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step440024 : Forces 13 101 16 [1,8,0,5,14,12,3,0,10,7,4,2] [] Required := by
  refine splitGap ?_ step447539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421660 : Forces 13 101 15 [1,8,0,5,14,12,3,0,10,7,4,2] [] Required := by
  refine advance 5 7 ?_ step440024
  decide +kernel

theorem step421661 : Forces 13 101 15 [1,8,0,5,0,12,3,14,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step383279 : Forces 13 101 14 [1,8,0,5,0,12,3,0,10,7,4,2] [] Required := by
  refine splitGap ?_ step421658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421659⟩, True.intro⟩, step421660⟩, True.intro⟩, True.intro⟩, step421661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312273 : Forces 13 101 13 [1,8,0,5,0,12,3,0,10,7,4,2] [] Required := by
  refine advance 9 12 ?_ step383279
  decide +kernel

theorem step312274 : Forces 13 101 13 [1,8,0,5,0,0,3,12,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step219216 : Forces 13 101 12 [1,8,0,5,0,0,3,0,10,7,4,2] [] Required := by
  refine splitGap ?_ step312270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312271⟩, True.intro⟩, step312272⟩, step312273⟩, True.intro⟩, step312274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141493 : Forces 13 101 11 [1,8,0,5,0,0,3,0,10,7,4,2] [] Required := by
  refine advance 9 11 ?_ step219216
  decide +kernel

theorem step80925 : Forces 13 101 10 [1,8,0,5,0,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step141488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141489⟩, True.intro⟩, step141490⟩, step141491⟩, True.intro⟩, step141492⟩, step141493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38617 : Forces 13 101 9 [1,8,0,5,0,0,3,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step80925
  decide +kernel

theorem step38618 : Forces 13 101 9 [1,0,8,5,0,0,3,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step38619 : Forces 13 101 9 [1,0,0,5,8,0,3,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step38620 : Forces 13 101 9 [1,0,0,5,0,8,3,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38621 : Forces 13 101 9 [1,0,0,5,0,0,3,8,0,7,4,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38622 : Forces 13 101 9 [1,0,0,5,0,0,3,0,8,7,4,2] [] Required := by
  refine priced 10000 [(263,p 0xc9883913c72905922082),(526,p 0x99283913c62905922082),(527,p 0x992838f3c62904922082),(263,p 0x990838f34529048a1082),(789,p 0x890838f2c529038a1082)] ?_
  decide +kernel

theorem step17361 : Forces 13 101 8 [1,0,0,5,0,0,3,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step38616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38617⟩, step38618⟩, True.intro⟩, step38619⟩, step38620⟩, True.intro⟩, step38621⟩, step38622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17362 : Forces 13 101 8 [1,0,0,0,5,0,3,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

end Pure13L101

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28292 : Forces 14 118 11 [1,3,0,0,0,5,0,0,7,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step52239 : Forces 14 118 12 [1,3,10,0,0,5,0,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step91291 : Forces 14 118 13 [1,3,10,11,0,5,0,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step91292 : Forces 14 118 13 [1,3,10,11,12,5,0,0,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step91293 : Forces 14 118 13 [1,3,10,11,0,5,12,0,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step91294 : Forces 14 118 13 [1,3,10,11,0,5,0,12,7,9,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(1363,p 0xd96b5111ce61a2948),(909,p 0x39ce)] ?_
  decide +kernel

theorem step91295 : Forces 14 118 13 [1,3,10,11,0,5,0,0,7,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step52240 : Forces 14 118 12 [1,3,10,11,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91292⟩, True.intro⟩, step91293⟩, step91294⟩, True.intro⟩, True.intro⟩, step91295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52241 : Forces 14 118 12 [1,3,10,0,11,5,0,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52242 : Forces 14 118 12 [1,3,10,0,0,5,11,0,7,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91296 : Forces 14 118 13 [1,3,10,0,0,5,0,11,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174199 : Forces 14 118 16 [1,3,10,12,0,5,0,11,7,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step174200 : Forces 14 118 16 [1,3,10,12,15,5,0,11,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step174201 : Forces 14 118 16 [1,3,10,12,0,5,15,11,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step174202 : Forces 14 118 16 [1,3,10,12,0,5,0,11,7,9,15,6,2] [] Required := by
  refine priced 11 [(1,p 0x1324e61e3148),(2,p 0x3c7398314a)] ?_
  decide +kernel

theorem step161924 : Forces 14 118 15 [1,3,10,12,0,5,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step174199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174200⟩, True.intro⟩, step174201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135178 : Forces 14 118 14 [1,3,10,12,0,5,0,11,7,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161924
  decide +kernel

theorem step91297 : Forces 14 118 13 [1,3,10,12,0,5,0,11,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135178
  decide +kernel

theorem step91298 : Forces 14 118 13 [1,3,10,0,12,5,0,11,7,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91299 : Forces 14 118 13 [1,3,10,0,0,5,12,11,7,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step91300 : Forces 14 118 13 [1,3,10,0,0,5,0,11,7,9,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step52243 : Forces 14 118 12 [1,3,10,0,0,5,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91297⟩, step91298⟩, True.intro⟩, step91299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52244 : Forces 14 118 12 [1,3,10,0,0,5,0,0,7,9,11,6,2] [] Required := by
  refine priced 10002 [(517,p 0x5d524e62278c41852082902),(62,p 0x55320e62278a41852082902),(27,p 0x55320e61e68a41852082902),(418,p 0x55320e61e68841842082102),(27,p 0x4d31ce61e68841842082102),(10,p 0x4d11ce61a3108),(99,p 0x4d11ce61a2908),(275,p 0x4d11ce61a2108),(89,p 0x1320e71a2108),(10,p 0x1120e7162108),(179,p 0x111ce7162108)] ?_
  decide +kernel

theorem step28293 : Forces 14 118 11 [1,3,10,0,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step52239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52240⟩, step52241⟩, True.intro⟩, step52242⟩, step52243⟩, True.intro⟩, True.intro⟩, step52244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52245 : Forces 14 118 12 [1,3,0,10,0,5,0,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step91301 : Forces 14 118 13 [1,3,11,10,0,5,0,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step91302 : Forces 14 118 13 [1,3,11,10,12,5,0,0,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step135179 : Forces 14 118 14 [1,3,11,10,0,5,12,0,7,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step135180 : Forces 14 118 14 [1,3,11,10,13,5,12,0,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step135181 : Forces 14 118 14 [1,3,11,10,0,5,12,13,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step135182 : Forces 14 118 14 [1,3,11,10,0,5,12,0,7,9,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step91303 : Forces 14 118 13 [1,3,11,10,0,5,12,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step135179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135180⟩, True.intro⟩, True.intro⟩, step135181⟩, True.intro⟩, True.intro⟩, step135182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135183 : Forces 14 118 14 [1,3,11,10,0,5,0,12,7,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step135184 : Forces 14 118 14 [1,3,11,10,13,5,0,12,7,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step135185 : Forces 14 118 14 [1,3,11,10,0,5,13,12,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step135186 : Forces 14 118 14 [1,3,11,10,0,5,0,12,7,9,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step91304 : Forces 14 118 13 [1,3,11,10,0,5,0,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step135183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135184⟩, True.intro⟩, step135185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91305 : Forces 14 118 13 [1,3,11,10,0,5,0,0,7,9,12,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step52246 : Forces 14 118 12 [1,3,11,10,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91302⟩, True.intro⟩, step91303⟩, step91304⟩, True.intro⟩, True.intro⟩, step91305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52247 : Forces 14 118 12 [1,3,0,10,11,5,0,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52248 : Forces 14 118 12 [1,3,0,10,0,5,11,0,7,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91306 : Forces 14 118 13 [1,3,0,10,0,5,0,11,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91307 : Forces 14 118 13 [1,3,12,10,0,5,0,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91308 : Forces 14 118 13 [1,3,0,10,12,5,0,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step135187 : Forces 14 118 14 [1,3,0,10,0,5,12,11,7,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135188 : Forces 14 118 14 [1,3,13,10,0,5,12,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step135189 : Forces 14 118 14 [1,3,0,10,13,5,12,11,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step135190 : Forces 14 118 14 [1,3,0,10,0,5,12,11,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step91309 : Forces 14 118 13 [1,3,0,10,0,5,12,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step135187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135188⟩, True.intro⟩, step135189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91310 : Forces 14 118 13 [1,3,0,10,0,5,0,11,7,9,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step52249 : Forces 14 118 12 [1,3,0,10,0,5,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91307⟩, True.intro⟩, step91308⟩, True.intro⟩, step91309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52250 : Forces 14 118 12 [1,3,0,10,0,5,0,0,7,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28294 : Forces 14 118 11 [1,3,0,10,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step52245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52246⟩, True.intro⟩, step52247⟩, True.intro⟩, step52248⟩, step52249⟩, True.intro⟩, True.intro⟩, step52250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52251 : Forces 14 118 12 [1,3,0,0,10,5,0,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step52252 : Forces 14 118 12 [1,3,11,0,10,5,0,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step52253 : Forces 14 118 12 [1,3,0,11,10,5,0,0,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step52254 : Forces 14 118 12 [1,3,0,0,10,5,11,0,7,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step52255 : Forces 14 118 12 [1,3,0,0,10,5,0,11,7,9,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step52256 : Forces 14 118 12 [1,3,0,0,10,5,0,0,7,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e60e728d24418820c2)] ?_
  decide +kernel

theorem step28295 : Forces 14 118 11 [1,3,0,0,10,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step52251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52252⟩, step52253⟩, True.intro⟩, True.intro⟩, step52254⟩, step52255⟩, True.intro⟩, True.intro⟩, step52256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52257 : Forces 14 118 12 [1,3,0,0,0,5,10,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step52258 : Forces 14 118 12 [1,3,11,0,0,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step91311 : Forces 14 118 13 [1,3,0,11,0,5,10,0,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91312 : Forces 14 118 13 [1,3,12,11,0,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91313 : Forces 14 118 13 [1,3,0,11,12,5,10,0,7,9,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4b94838a4184a0a34618830c2),(527,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step91314 : Forces 14 118 13 [1,3,0,11,0,5,10,12,7,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6826394834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91315 : Forces 14 118 13 [1,3,0,11,0,5,10,0,7,9,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52259 : Forces 14 118 12 [1,3,0,11,0,5,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91312⟩, True.intro⟩, step91313⟩, True.intro⟩, True.intro⟩, step91314⟩, True.intro⟩, True.intro⟩, step91315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52260 : Forces 14 118 12 [1,3,0,0,11,5,10,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52261 : Forces 14 118 12 [1,3,0,0,0,5,10,11,7,9,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step52262 : Forces 14 118 12 [1,3,0,0,0,5,10,0,7,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28296 : Forces 14 118 11 [1,3,0,0,0,5,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step52257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52258⟩, step52259⟩, step52260⟩, True.intro⟩, True.intro⟩, step52261⟩, True.intro⟩, True.intro⟩, step52262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52263 : Forces 14 118 12 [1,3,0,0,0,5,0,10,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step91316 : Forces 14 118 13 [1,3,11,0,0,5,0,10,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91317 : Forces 14 118 13 [1,3,11,12,0,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91318 : Forces 14 118 13 [1,3,11,0,12,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step91319 : Forces 14 118 13 [1,3,11,0,0,5,12,10,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step91320 : Forces 14 118 13 [1,3,11,0,0,5,0,10,7,9,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step52264 : Forces 14 118 12 [1,3,11,0,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91317⟩, step91318⟩, True.intro⟩, step91319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91321 : Forces 14 118 13 [1,3,0,11,0,5,0,10,7,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91322 : Forces 14 118 13 [1,3,12,11,0,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step91323 : Forces 14 118 13 [1,3,0,11,12,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step91324 : Forces 14 118 13 [1,3,0,11,0,5,12,10,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step91325 : Forces 14 118 13 [1,3,0,11,0,5,0,10,7,9,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step52265 : Forces 14 118 12 [1,3,0,11,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step91321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91322⟩, True.intro⟩, step91323⟩, True.intro⟩, step91324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52266 : Forces 14 118 12 [1,3,0,0,11,5,0,10,7,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step52267 : Forces 14 118 12 [1,3,0,0,0,5,11,10,7,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step52268 : Forces 14 118 12 [1,3,0,0,0,5,0,10,7,9,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28297 : Forces 14 118 11 [1,3,0,0,0,5,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step52263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52264⟩, step52265⟩, step52266⟩, True.intro⟩, step52267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28298 : Forces 14 118 11 [1,3,0,0,0,5,0,0,7,9,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step14950 : Forces 14 118 10 [1,3,0,0,0,5,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step28292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28293⟩, step28294⟩, step28295⟩, True.intro⟩, step28296⟩, step28297⟩, True.intro⟩, True.intro⟩, step28298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28299 : Forces 14 118 11 [1,3,0,0,0,5,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step28300 : Forces 14 118 11 [1,3,10,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x1729492678e730d24420c2104),(1,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step52269 : Forces 14 118 12 [1,3,0,10,0,5,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step52270 : Forces 14 118 12 [1,3,11,10,0,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step91326 : Forces 14 118 13 [1,3,0,10,11,5,0,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step91327 : Forces 14 118 13 [1,3,12,10,11,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91328 : Forces 14 118 13 [1,3,0,10,11,5,12,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step135191 : Forces 14 118 14 [1,3,0,10,11,5,0,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step135192 : Forces 14 118 14 [1,3,13,10,11,5,0,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step161925 : Forces 14 118 15 [1,3,0,10,11,5,13,12,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step161926 : Forces 14 118 15 [1,3,14,10,11,5,13,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161927 : Forces 14 118 15 [1,3,0,10,11,5,13,12,7,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step135193 : Forces 14 118 14 [1,3,0,10,11,5,13,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step161925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135194 : Forces 14 118 14 [1,3,0,10,11,5,0,12,7,13,9,6,2] [] Required := by
  refine priced 9997 [(417,p 0xa94730939441c834618830c2),(416,p 0x992730939441c834618830c2)] ?_
  decide +kernel

theorem step91329 : Forces 14 118 13 [1,3,0,10,11,5,0,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step135191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135193⟩, True.intro⟩, True.intro⟩, step135194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91330 : Forces 14 118 13 [1,3,0,10,11,5,0,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step52271 : Forces 14 118 12 [1,3,0,10,11,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step91326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91328⟩, step91329⟩, True.intro⟩, step91330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91331 : Forces 14 118 13 [1,3,0,10,0,5,11,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91332 : Forces 14 118 13 [1,3,12,10,0,5,11,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91333 : Forces 14 118 13 [1,3,0,10,12,5,11,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step135195 : Forces 14 118 14 [1,3,0,10,0,5,11,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135196 : Forces 14 118 14 [1,3,13,10,0,5,11,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135197 : Forces 14 118 14 [1,3,0,10,13,5,11,12,7,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step135198 : Forces 14 118 14 [1,3,0,10,0,5,11,12,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step91334 : Forces 14 118 13 [1,3,0,10,0,5,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step135195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135196⟩, True.intro⟩, step135197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91335 : Forces 14 118 13 [1,3,0,10,0,5,11,0,7,12,9,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52272 : Forces 14 118 12 [1,3,0,10,0,5,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step91331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91332⟩, True.intro⟩, step91333⟩, True.intro⟩, True.intro⟩, step91334⟩, True.intro⟩, step91335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91336 : Forces 14 118 13 [1,3,0,10,0,5,0,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91337 : Forces 14 118 13 [1,3,12,10,0,5,0,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91338 : Forces 14 118 13 [1,3,0,10,12,5,0,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step91339 : Forces 14 118 13 [1,3,0,10,0,5,12,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91340 : Forces 14 118 13 [1,3,0,10,0,5,0,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step52273 : Forces 14 118 12 [1,3,0,10,0,5,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step91336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91337⟩, True.intro⟩, step91338⟩, True.intro⟩, step91339⟩, True.intro⟩, True.intro⟩, step91340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52274 : Forces 14 118 12 [1,3,0,10,0,5,0,0,7,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28301 : Forces 14 118 11 [1,3,0,10,0,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step52269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52270⟩, True.intro⟩, step52271⟩, True.intro⟩, step52272⟩, step52273⟩, True.intro⟩, step52274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28302 : Forces 14 118 11 [1,3,0,0,10,5,0,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step28303 : Forces 14 118 11 [1,3,0,0,0,5,10,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28304 : Forces 14 118 11 [1,3,0,0,0,5,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28305 : Forces 14 118 11 [1,3,0,0,0,5,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14951 : Forces 14 118 10 [1,3,0,0,0,5,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28300⟩, step28301⟩, step28302⟩, True.intro⟩, step28303⟩, step28304⟩, True.intro⟩, step28305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14952 : Forces 14 118 10 [1,3,0,0,0,5,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step28306 : Forces 14 118 11 [1,3,9,0,0,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step28307 : Forces 14 118 11 [1,3,9,10,0,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b356a2eaa241cc3c62902946),(1428,p 0x1344739c294a),(1429,p 0x9a239ce)] ?_
  decide +kernel

theorem step28308 : Forces 14 118 11 [1,3,9,0,10,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x6cd5a8daea92730839478c41862083102),(1,p 0x6cd5a8aaa890730739468841842082102),(1,p 0x5ad64d13c73982108),(6,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step28309 : Forces 14 118 11 [1,3,9,0,0,5,10,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step52275 : Forces 14 118 12 [1,3,9,0,0,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step52276 : Forces 14 118 12 [1,3,9,11,0,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step52277 : Forces 14 118 12 [1,3,9,0,11,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step52278 : Forces 14 118 12 [1,3,9,0,0,5,11,10,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step161928 : Forces 14 118 15 [1,3,9,0,0,5,0,10,11,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174203 : Forces 14 118 16 [1,3,9,14,0,5,0,10,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step181054 : Forces 14 118 17 [1,3,9,14,15,5,0,10,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step181055 : Forces 14 118 17 [1,3,9,14,15,5,16,10,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step181056 : Forces 14 118 17 [1,3,9,14,15,5,0,10,11,7,16,6,2] [] Required := by
  refine collision 3 5 9 12 29 ?_
  decide +kernel

theorem step174204 : Forces 14 118 16 [1,3,9,14,15,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181057 : Forces 14 118 17 [1,3,9,14,0,5,15,10,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step181058 : Forces 14 118 17 [1,3,9,14,16,5,15,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step181059 : Forces 14 118 17 [1,3,9,14,0,5,15,10,11,7,16,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step174205 : Forces 14 118 16 [1,3,9,14,0,5,15,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174206 : Forces 14 118 16 [1,3,9,14,0,5,0,10,11,7,15,6,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step161929 : Forces 14 118 15 [1,3,9,14,0,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174204⟩, True.intro⟩, step174205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174207 : Forces 14 118 16 [1,3,9,0,14,5,0,10,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174208 : Forces 14 118 16 [1,3,9,15,14,5,0,10,11,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step181060 : Forces 14 118 17 [1,3,9,0,14,5,15,10,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181061 : Forces 14 118 17 [1,3,9,16,14,5,15,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step181062 : Forces 14 118 17 [1,3,9,0,14,5,15,10,11,7,16,6,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step174209 : Forces 14 118 16 [1,3,9,0,14,5,15,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174210 : Forces 14 118 16 [1,3,9,0,14,5,0,10,11,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161930 : Forces 14 118 15 [1,3,9,0,14,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174208⟩, True.intro⟩, True.intro⟩, step174209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174211 : Forces 14 118 16 [1,3,9,0,0,5,14,10,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step174212 : Forces 14 118 16 [1,3,9,15,0,5,14,10,11,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step181063 : Forces 14 118 17 [1,3,9,0,15,5,14,10,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181064 : Forces 14 118 17 [1,3,9,16,15,5,14,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step181065 : Forces 14 118 17 [1,3,9,0,15,5,14,10,11,7,16,6,2] [] Required := by
  refine collision 6 8 10 13 24 ?_
  decide +kernel

theorem step174213 : Forces 14 118 16 [1,3,9,0,15,5,14,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174214 : Forces 14 118 16 [1,3,9,0,0,5,14,10,11,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161931 : Forces 14 118 15 [1,3,9,0,0,5,14,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174212⟩, step174213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161932 : Forces 14 118 15 [1,3,9,0,0,5,0,10,11,7,14,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135199 : Forces 14 118 14 [1,3,9,0,0,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step161928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161929⟩, step161930⟩, True.intro⟩, step161931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91341 : Forces 14 118 13 [1,3,9,0,0,5,0,10,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step135199
  decide +kernel

theorem step52279 : Forces 14 118 12 [1,3,9,0,0,5,0,10,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step91341
  decide +kernel

theorem step52280 : Forces 14 118 12 [1,3,9,0,0,5,0,10,0,7,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step28310 : Forces 14 118 11 [1,3,9,0,0,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step52275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52276⟩, step52277⟩, True.intro⟩, step52278⟩, True.intro⟩, step52279⟩, True.intro⟩, step52280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52281 : Forces 14 118 12 [1,3,9,0,0,5,0,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step52282 : Forces 14 118 12 [1,3,9,11,0,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x366ad435692ea9473111ca40c51862883142),(588,p 0x6cd5a85ad25511ce61a3148),(1177,p 0x2239ce)] ?_
  decide +kernel

theorem step52283 : Forces 14 118 12 [1,3,9,0,11,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 9997 [(526,p 0x366ad435692ea92730839478c41862083102),(1579,p 0x18b5933c73982108),(1579,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step52284 : Forces 14 118 12 [1,3,9,0,0,5,11,0,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step161933 : Forces 14 118 15 [1,3,9,0,0,5,0,11,10,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174215 : Forces 14 118 16 [1,3,9,14,0,5,0,11,10,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step174216 : Forces 14 118 16 [1,3,9,14,15,5,0,11,10,7,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step174217 : Forces 14 118 16 [1,3,9,14,0,5,15,11,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step174218 : Forces 14 118 16 [1,3,9,14,0,5,0,11,10,7,15,6,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step161934 : Forces 14 118 15 [1,3,9,14,0,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step174215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174216⟩, True.intro⟩, step174217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174219 : Forces 14 118 16 [1,3,9,0,14,5,0,11,10,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174220 : Forces 14 118 16 [1,3,9,15,14,5,0,11,10,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step181066 : Forces 14 118 17 [1,3,9,0,14,5,15,11,10,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181067 : Forces 14 118 17 [1,3,9,16,14,5,15,11,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step181068 : Forces 14 118 17 [1,3,9,0,14,5,15,11,10,7,16,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174221 : Forces 14 118 16 [1,3,9,0,14,5,15,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step181066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174222 : Forces 14 118 16 [1,3,9,0,14,5,0,11,10,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161935 : Forces 14 118 15 [1,3,9,0,14,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step174219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174220⟩, True.intro⟩, True.intro⟩, step174221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174223 : Forces 14 118 16 [1,3,9,0,0,5,14,11,10,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step174224 : Forces 14 118 16 [1,3,9,15,0,5,14,11,10,7,0,6,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step181069 : Forces 14 118 17 [1,3,9,0,15,5,14,11,10,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181070 : Forces 14 118 17 [1,3,9,16,15,5,14,11,10,7,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step186453 : Forces 14 118 19 [1,3,9,0,15,5,14,11,10,7,16,6,2] [18] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186454 : Forces 14 118 19 [1,3,9,18,15,5,14,11,10,7,16,6,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step185044 : Forces 14 118 18 [1,3,9,0,15,5,14,11,10,7,16,6,2] [] Required := by
  refine splitGap ?_ step186453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181071 : Forces 14 118 17 [1,3,9,0,15,5,14,11,10,7,16,6,2] [] Required := by
  refine advance 8 10 ?_ step185044
  decide +kernel

theorem step174225 : Forces 14 118 16 [1,3,9,0,15,5,14,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step181069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174226 : Forces 14 118 16 [1,3,9,0,0,5,14,11,10,7,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161936 : Forces 14 118 15 [1,3,9,0,0,5,14,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step174223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174224⟩, step174225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161937 : Forces 14 118 15 [1,3,9,0,0,5,0,11,10,7,14,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135200 : Forces 14 118 14 [1,3,9,0,0,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step161933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161934⟩, step161935⟩, True.intro⟩, step161936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91342 : Forces 14 118 13 [1,3,9,0,0,5,0,11,10,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step135200
  decide +kernel

theorem step52285 : Forces 14 118 12 [1,3,9,0,0,5,0,11,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step91342
  decide +kernel

theorem step52286 : Forces 14 118 12 [1,3,9,0,0,5,0,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28311 : Forces 14 118 11 [1,3,9,0,0,5,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step52281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52282⟩, step52283⟩, True.intro⟩, step52284⟩, step52285⟩, True.intro⟩, True.intro⟩, step52286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28312 : Forces 14 118 11 [1,3,9,0,0,5,0,0,0,7,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x5513c73986922106)] ?_
  decide +kernel

theorem step14953 : Forces 14 118 10 [1,3,9,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28307⟩, step28308⟩, True.intro⟩, step28309⟩, step28310⟩, step28311⟩, True.intro⟩, step28312⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

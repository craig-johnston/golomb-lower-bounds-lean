import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35369 : Forces 13 101 9 [1,0,0,3,0,7,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step135175 : Forces 13 101 11 [1,8,0,3,0,7,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211700 : Forces 13 101 12 [1,8,10,3,0,7,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step211701 : Forces 13 101 12 [1,8,10,3,11,7,0,5,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step211702 : Forces 13 101 12 [1,8,10,3,0,7,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step304282 : Forces 13 101 13 [1,8,10,3,0,7,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304283 : Forces 13 101 13 [1,8,10,3,12,7,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step304284 : Forces 13 101 13 [1,8,10,3,0,7,12,5,11,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step304285 : Forces 13 101 13 [1,8,10,3,0,7,0,5,11,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211703 : Forces 13 101 12 [1,8,10,3,0,7,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304283⟩, True.intro⟩, step304284⟩, True.intro⟩, True.intro⟩, step304285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211704 : Forces 13 101 12 [1,8,10,3,0,7,0,5,0,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step135176 : Forces 13 101 11 [1,8,10,3,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211701⟩, True.intro⟩, step211702⟩, True.intro⟩, step211703⟩, step211704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135177 : Forces 13 101 11 [1,8,0,3,10,7,0,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step211705 : Forces 13 101 12 [1,8,0,3,0,7,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211706 : Forces 13 101 12 [1,8,11,3,0,7,10,5,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step211707 : Forces 13 101 12 [1,8,0,3,11,7,10,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step304286 : Forces 13 101 13 [1,8,0,3,0,7,10,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304287 : Forces 13 101 13 [1,8,12,3,0,7,10,5,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304288 : Forces 13 101 13 [1,8,0,3,12,7,10,5,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step304289 : Forces 13 101 13 [1,8,0,3,0,7,10,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211708 : Forces 13 101 12 [1,8,0,3,0,7,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304287⟩, True.intro⟩, step304288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211709 : Forces 13 101 12 [1,8,0,3,0,7,10,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135178 : Forces 13 101 11 [1,8,0,3,0,7,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211706⟩, True.intro⟩, step211707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211708⟩, step211709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211710 : Forces 13 101 12 [1,8,0,3,0,7,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304290 : Forces 13 101 13 [1,8,11,3,0,7,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304291 : Forces 13 101 13 [1,8,11,3,12,7,0,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304292 : Forces 13 101 13 [1,8,11,3,0,7,12,5,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step304293 : Forces 13 101 13 [1,8,11,3,0,7,0,5,10,12,4,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step211711 : Forces 13 101 12 [1,8,11,3,0,7,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step304290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304291⟩, True.intro⟩, step304292⟩, True.intro⟩, True.intro⟩, step304293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211712 : Forces 13 101 12 [1,8,0,3,11,7,0,5,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step304294 : Forces 13 101 13 [1,8,0,3,0,7,11,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304295 : Forces 13 101 13 [1,8,12,3,0,7,11,5,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304296 : Forces 13 101 13 [1,8,0,3,12,7,11,5,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304297 : Forces 13 101 13 [1,8,0,3,0,7,11,5,10,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211713 : Forces 13 101 12 [1,8,0,3,0,7,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step304294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304295⟩, True.intro⟩, step304296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211714 : Forces 13 101 12 [1,8,0,3,0,7,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135179 : Forces 13 101 11 [1,8,0,3,0,7,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step211710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211711⟩, True.intro⟩, step211712⟩, True.intro⟩, step211713⟩, True.intro⟩, True.intro⟩, step211714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211715 : Forces 13 101 12 [1,8,0,3,0,7,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211716 : Forces 13 101 12 [1,8,11,3,0,7,0,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211717 : Forces 13 101 12 [1,8,0,3,11,7,0,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211718 : Forces 13 101 12 [1,8,0,3,0,7,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step211719 : Forces 13 101 12 [1,8,0,3,0,7,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step135180 : Forces 13 101 11 [1,8,0,3,0,7,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step211715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211716⟩, True.intro⟩, step211717⟩, True.intro⟩, step211718⟩, True.intro⟩, step211719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75290 : Forces 13 101 10 [1,8,0,3,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135176⟩, True.intro⟩, step135177⟩, True.intro⟩, step135178⟩, True.intro⟩, step135179⟩, step135180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35370 : Forces 13 101 9 [1,8,0,3,0,7,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75290
  decide +kernel

theorem step75291 : Forces 13 101 10 [1,0,8,3,0,7,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step75292 : Forces 13 101 10 [1,9,8,3,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x3299294111ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step75293 : Forces 13 101 10 [1,0,8,3,9,7,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step135181 : Forces 13 101 11 [1,0,8,3,0,7,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step135182 : Forces 13 101 11 [1,10,8,3,0,7,9,5,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step135183 : Forces 13 101 11 [1,0,8,3,10,7,9,5,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step135184 : Forces 13 101 11 [1,0,8,3,0,7,9,5,10,0,4,2] [] Required := by
  refine priced 9999 [(77,p 0xc98a48c520628e2d4626494820a31a3082),(923,p 0x32629229481e314814a3122082),(615,p 0x1929491a314814a3122082)] ?_
  decide +kernel

theorem step135185 : Forces 13 101 11 [1,0,8,3,0,7,9,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step75294 : Forces 13 101 10 [1,0,8,3,0,7,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135182⟩, True.intro⟩, True.intro⟩, step135183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135184⟩, step135185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75295 : Forces 13 101 10 [1,0,8,3,0,7,0,5,9,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a41524e622394818a3162882),(384,p 0x19314918a41324e61e394818a3162882),(385,p 0x19314914a41324e61a314814a3122082),(769,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step135186 : Forces 13 101 11 [1,0,8,3,0,7,0,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step135187 : Forces 13 101 11 [1,10,8,3,0,7,0,5,0,9,4,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step135188 : Forces 13 101 11 [1,0,8,3,10,7,0,5,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135189 : Forces 13 101 11 [1,0,8,3,0,7,10,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step135190 : Forces 13 101 11 [1,0,8,3,0,7,0,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step75296 : Forces 13 101 10 [1,0,8,3,0,7,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step135186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135187⟩, True.intro⟩, True.intro⟩, step135188⟩, True.intro⟩, step135189⟩, True.intro⟩, step135190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35371 : Forces 13 101 9 [1,0,8,3,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step75291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75292⟩, True.intro⟩, True.intro⟩, step75293⟩, True.intro⟩, step75294⟩, True.intro⟩, step75295⟩, step75296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35372 : Forces 13 101 9 [1,0,0,3,8,7,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c96941120e61072883906962882)] ?_
  decide +kernel

theorem step75297 : Forces 13 101 10 [1,0,0,3,0,7,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211720 : Forces 13 101 12 [1,9,0,3,0,7,8,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211721 : Forces 13 101 12 [1,9,11,3,0,7,8,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211722 : Forces 13 101 12 [1,9,0,3,11,7,8,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step304298 : Forces 13 101 13 [1,9,0,3,0,7,8,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304299 : Forces 13 101 13 [1,9,12,3,0,7,8,5,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step304300 : Forces 13 101 13 [1,9,0,3,12,7,8,5,11,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step304301 : Forces 13 101 13 [1,9,0,3,0,7,8,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211723 : Forces 13 101 12 [1,9,0,3,0,7,8,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step304298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304299⟩, True.intro⟩, step304300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211724 : Forces 13 101 12 [1,9,0,3,0,7,8,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135191 : Forces 13 101 11 [1,9,0,3,0,7,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211721⟩, True.intro⟩, step211722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211723⟩, step211724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75298 : Forces 13 101 10 [1,9,0,3,0,7,8,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135191
  decide +kernel

theorem step135192 : Forces 13 101 11 [1,0,9,3,0,7,8,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step135193 : Forces 13 101 11 [1,10,9,3,0,7,8,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step135194 : Forces 13 101 11 [1,0,9,3,10,7,8,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step135195 : Forces 13 101 11 [1,0,9,3,0,7,8,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step211725 : Forces 13 101 12 [1,0,9,3,0,7,8,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step211726 : Forces 13 101 12 [1,11,9,3,0,7,8,5,0,10,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211727 : Forces 13 101 12 [1,0,9,3,11,7,8,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211728 : Forces 13 101 12 [1,0,9,3,0,7,8,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step135196 : Forces 13 101 11 [1,0,9,3,0,7,8,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step211725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step211726⟩, True.intro⟩, True.intro⟩, step211727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75299 : Forces 13 101 10 [1,0,9,3,0,7,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135193⟩, True.intro⟩, True.intro⟩, step135194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135195⟩, step135196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75300 : Forces 13 101 10 [1,0,0,3,9,7,8,5,0,0,4,2] [] Required := by
  refine priced 10001 [(471,p 0x65931281693894986962882),(117,p 0x32c96940949c5962082),(118,p 0x32c92940949c5922082),(118,p 0x32c92940949c4922082),(117,p 0x196494a04922082),(353,p 0x195c94a04922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step75301 : Forces 13 101 10 [1,0,0,3,0,7,8,5,9,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75302 : Forces 13 101 10 [1,0,0,3,0,7,8,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step35373 : Forces 13 101 9 [1,0,0,3,0,7,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step75297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75298⟩, step75299⟩, True.intro⟩, step75300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75301⟩, step75302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75303 : Forces 13 101 10 [1,0,0,3,0,7,0,5,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step211729 : Forces 13 101 12 [1,9,0,3,0,7,0,5,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304302 : Forces 13 101 13 [1,9,11,3,0,7,0,5,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304303 : Forces 13 101 13 [1,9,11,3,12,7,0,5,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step304304 : Forces 13 101 13 [1,9,11,3,0,7,12,5,8,0,4,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step304305 : Forces 13 101 13 [1,9,11,3,0,7,0,5,8,12,4,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step211730 : Forces 13 101 12 [1,9,11,3,0,7,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step304302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304303⟩, True.intro⟩, step304304⟩, True.intro⟩, True.intro⟩, step304305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211731 : Forces 13 101 12 [1,9,0,3,11,7,0,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step304306 : Forces 13 101 13 [1,9,0,3,0,7,11,5,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304307 : Forces 13 101 13 [1,9,12,3,0,7,11,5,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step304308 : Forces 13 101 13 [1,9,0,3,12,7,11,5,8,0,4,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e3c618830c2),(237,p 0xc98a48c520628e34518828c2),(207,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step304309 : Forces 13 101 13 [1,9,0,3,0,7,11,5,8,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211732 : Forces 13 101 12 [1,9,0,3,0,7,11,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step304306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304307⟩, True.intro⟩, step304308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211733 : Forces 13 101 12 [1,9,0,3,0,7,0,5,8,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135197 : Forces 13 101 11 [1,9,0,3,0,7,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step211729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211730⟩, True.intro⟩, step211731⟩, True.intro⟩, step211732⟩, True.intro⟩, True.intro⟩, step211733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75304 : Forces 13 101 10 [1,9,0,3,0,7,0,5,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135197
  decide +kernel

theorem step75305 : Forces 13 101 10 [1,0,9,3,0,7,0,5,8,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a41524e622394818a3162882),(384,p 0x19314918a41324e61e394818a3162882),(385,p 0x19314914a41324e61a314814a3122082),(769,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step75306 : Forces 13 101 10 [1,0,0,3,9,7,0,5,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step75307 : Forces 13 101 10 [1,0,0,3,0,7,9,5,8,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75308 : Forces 13 101 10 [1,0,0,3,0,7,0,5,8,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step35374 : Forces 13 101 9 [1,0,0,3,0,7,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step75303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75304⟩, step75305⟩, True.intro⟩, step75306⟩, True.intro⟩, step75307⟩, True.intro⟩, True.intro⟩, step75308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75309 : Forces 13 101 10 [1,0,0,3,0,7,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step211734 : Forces 13 101 12 [1,9,0,3,0,7,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211735 : Forces 13 101 12 [1,9,11,3,0,7,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211736 : Forces 13 101 12 [1,9,0,3,11,7,0,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377490 : Forces 13 101 14 [1,9,0,3,0,7,11,5,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377491 : Forces 13 101 14 [1,9,13,3,0,7,11,5,0,8,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377492 : Forces 13 101 14 [1,9,0,3,13,7,11,5,0,8,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377493 : Forces 13 101 14 [1,9,0,3,0,7,11,5,13,8,4,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step304310 : Forces 13 101 13 [1,9,0,3,0,7,11,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step377490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377491⟩, True.intro⟩, step377492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211737 : Forces 13 101 12 [1,9,0,3,0,7,11,5,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step304310
  decide +kernel

theorem step211738 : Forces 13 101 12 [1,9,0,3,0,7,0,5,11,8,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step135198 : Forces 13 101 11 [1,9,0,3,0,7,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step211734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211735⟩, True.intro⟩, step211736⟩, True.intro⟩, step211737⟩, True.intro⟩, step211738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75310 : Forces 13 101 10 [1,9,0,3,0,7,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step135198
  decide +kernel

theorem step75311 : Forces 13 101 10 [1,0,9,3,0,7,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step75312 : Forces 13 101 10 [1,0,0,3,9,7,0,5,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step75313 : Forces 13 101 10 [1,0,0,3,0,7,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step75314 : Forces 13 101 10 [1,0,0,3,0,7,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step35375 : Forces 13 101 9 [1,0,0,3,0,7,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step75309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75310⟩, step75311⟩, True.intro⟩, step75312⟩, True.intro⟩, step75313⟩, True.intro⟩, step75314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15812 : Forces 13 101 8 [1,0,0,3,0,7,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35370⟩, step35371⟩, True.intro⟩, step35372⟩, True.intro⟩, step35373⟩, True.intro⟩, step35374⟩, step35375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35376 : Forces 13 101 9 [1,0,0,3,0,0,7,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step135199 : Forces 13 101 11 [1,8,0,3,0,0,7,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step135200 : Forces 13 101 11 [1,8,10,3,0,0,7,5,0,0,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x65525281293913452902946),(1428,p 0x653252812938f2c52902946)] ?_
  decide +kernel

theorem step211739 : Forces 13 101 12 [1,8,0,3,10,0,7,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211740 : Forces 13 101 12 [1,8,11,3,10,0,7,5,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x195c94a04a4e4473143188),(1,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step211741 : Forces 13 101 12 [1,8,0,3,10,11,7,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step211742 : Forces 13 101 12 [1,8,0,3,10,0,7,5,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step418483 : Forces 13 101 15 [1,8,0,3,10,0,7,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418484 : Forces 13 101 15 [1,8,14,3,10,0,7,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step446701 : Forces 13 101 17 [1,8,0,3,10,14,7,5,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446702 : Forces 13 101 17 [1,8,16,3,10,14,7,5,0,11,4,2] [] Required := by
  refine collision 1 3 4 6 24 ?_
  decide +kernel

theorem step446703 : Forces 13 101 17 [1,8,0,3,10,14,7,5,16,11,4,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step438609 : Forces 13 101 16 [1,8,0,3,10,14,7,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step446701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418485 : Forces 13 101 15 [1,8,0,3,10,14,7,5,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step438609
  decide +kernel

theorem step418486 : Forces 13 101 15 [1,8,0,3,10,0,7,5,14,11,4,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step377494 : Forces 13 101 14 [1,8,0,3,10,0,7,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step418483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418484⟩, True.intro⟩, True.intro⟩, step418485⟩, True.intro⟩, True.intro⟩, step418486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304311 : Forces 13 101 13 [1,8,0,3,10,0,7,5,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step377494
  decide +kernel

theorem step211743 : Forces 13 101 12 [1,8,0,3,10,0,7,5,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step304311
  decide +kernel

theorem step135201 : Forces 13 101 11 [1,8,0,3,10,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211740⟩, True.intro⟩, True.intro⟩, step211741⟩, True.intro⟩, True.intro⟩, step211742⟩, step211743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211744 : Forces 13 101 12 [1,8,0,3,0,10,7,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211745 : Forces 13 101 12 [1,8,11,3,0,10,7,5,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step377495 : Forces 13 101 14 [1,8,0,3,11,10,7,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step377496 : Forces 13 101 14 [1,8,13,3,11,10,7,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step377497 : Forces 13 101 14 [1,8,0,3,11,10,7,5,13,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step377498 : Forces 13 101 14 [1,8,0,3,11,10,7,5,0,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step304312 : Forces 13 101 13 [1,8,0,3,11,10,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step377495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377497⟩, step377498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211746 : Forces 13 101 12 [1,8,0,3,11,10,7,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304312
  decide +kernel

theorem step377499 : Forces 13 101 14 [1,8,0,3,0,10,7,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377500 : Forces 13 101 14 [1,8,13,3,0,10,7,5,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step377501 : Forces 13 101 14 [1,8,0,3,13,10,7,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step377502 : Forces 13 101 14 [1,8,0,3,0,10,7,5,11,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step304313 : Forces 13 101 13 [1,8,0,3,0,10,7,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step377499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377500⟩, True.intro⟩, step377501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211747 : Forces 13 101 12 [1,8,0,3,0,10,7,5,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304313
  decide +kernel

theorem step211748 : Forces 13 101 12 [1,8,0,3,0,10,7,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135202 : Forces 13 101 11 [1,8,0,3,0,10,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211745⟩, True.intro⟩, step211746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211747⟩, step211748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211749 : Forces 13 101 12 [1,8,0,3,0,0,7,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211750 : Forces 13 101 12 [1,8,11,3,0,0,7,5,10,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step211751 : Forces 13 101 12 [1,8,0,3,11,0,7,5,10,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step377503 : Forces 13 101 14 [1,8,0,3,0,11,7,5,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377504 : Forces 13 101 14 [1,8,13,3,0,11,7,5,10,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step377505 : Forces 13 101 14 [1,8,0,3,13,11,7,5,10,0,4,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step377506 : Forces 13 101 14 [1,8,0,3,0,11,7,5,10,13,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step304314 : Forces 13 101 13 [1,8,0,3,0,11,7,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step377503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377504⟩, True.intro⟩, step377505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211752 : Forces 13 101 12 [1,8,0,3,0,11,7,5,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304314
  decide +kernel

theorem step211753 : Forces 13 101 12 [1,8,0,3,0,0,7,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135203 : Forces 13 101 11 [1,8,0,3,0,0,7,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step211749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211750⟩, True.intro⟩, step211751⟩, step211752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211754 : Forces 13 101 12 [1,8,0,3,0,0,7,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211755 : Forces 13 101 12 [1,8,11,3,0,0,7,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211756 : Forces 13 101 12 [1,8,0,3,11,0,7,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step377507 : Forces 13 101 14 [1,8,0,3,0,11,7,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377508 : Forces 13 101 14 [1,8,13,3,0,11,7,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377509 : Forces 13 101 14 [1,8,0,3,13,11,7,5,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377510 : Forces 13 101 14 [1,8,0,3,0,11,7,5,13,10,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step304315 : Forces 13 101 13 [1,8,0,3,0,11,7,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step377507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377508⟩, True.intro⟩, step377509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211757 : Forces 13 101 12 [1,8,0,3,0,11,7,5,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step304315
  decide +kernel

theorem step211758 : Forces 13 101 12 [1,8,0,3,0,0,7,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step135204 : Forces 13 101 11 [1,8,0,3,0,0,7,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step211754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211755⟩, True.intro⟩, step211756⟩, step211757⟩, True.intro⟩, True.intro⟩, step211758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75315 : Forces 13 101 10 [1,8,0,3,0,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step135199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135200⟩, True.intro⟩, step135201⟩, step135202⟩, True.intro⟩, True.intro⟩, step135203⟩, step135204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35377 : Forces 13 101 9 [1,8,0,3,0,0,7,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75315
  decide +kernel

theorem step35378 : Forces 13 101 9 [1,0,8,3,0,0,7,5,0,0,4,2] [] Required := by
  refine priced 10002 [(588,p 0x32c98940c49c9a241481ca3162882),(294,p 0x32a92940949c89a294814a3122082),(589,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step35379 : Forces 13 101 9 [1,0,0,3,8,0,7,5,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step75316 : Forces 13 101 10 [1,0,0,3,0,8,7,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211759 : Forces 13 101 12 [1,9,0,3,0,8,7,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211760 : Forces 13 101 12 [1,9,11,3,0,8,7,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211761 : Forces 13 101 12 [1,9,0,3,11,8,7,5,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step377511 : Forces 13 101 14 [1,9,0,3,0,8,7,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377512 : Forces 13 101 14 [1,9,13,3,0,8,7,5,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step377513 : Forces 13 101 14 [1,9,0,3,13,8,7,5,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step377514 : Forces 13 101 14 [1,9,0,3,0,8,7,5,11,13,4,2] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step304316 : Forces 13 101 13 [1,9,0,3,0,8,7,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step377511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377512⟩, True.intro⟩, step377513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211762 : Forces 13 101 12 [1,9,0,3,0,8,7,5,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step304316
  decide +kernel

theorem step211763 : Forces 13 101 12 [1,9,0,3,0,8,7,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135205 : Forces 13 101 11 [1,9,0,3,0,8,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step211759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211760⟩, True.intro⟩, step211761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211762⟩, step211763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75317 : Forces 13 101 10 [1,9,0,3,0,8,7,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135205
  decide +kernel

theorem step75318 : Forces 13 101 10 [1,0,9,3,0,8,7,5,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step75319 : Forces 13 101 10 [1,0,0,3,9,8,7,5,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step75320 : Forces 13 101 10 [1,0,0,3,0,8,7,5,9,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75321 : Forces 13 101 10 [1,0,0,3,0,8,7,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step35380 : Forces 13 101 9 [1,0,0,3,0,8,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step75316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75317⟩, step75318⟩, True.intro⟩, step75319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75320⟩, step75321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35381 : Forces 13 101 9 [1,0,0,3,0,0,7,5,8,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(834,p 0x631848a1082)] ?_
  decide +kernel

theorem step35382 : Forces 13 101 9 [1,0,0,3,0,0,7,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step15813 : Forces 13 101 8 [1,0,0,3,0,0,7,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35377⟩, step35378⟩, True.intro⟩, step35379⟩, step35380⟩, True.intro⟩, True.intro⟩, step35381⟩, step35382⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

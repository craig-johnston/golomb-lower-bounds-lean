import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23047 : Forces 13 101 9 [1,2,0,5,0,6,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23048 : Forces 13 101 9 [1,2,8,5,0,6,0,7,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step23049 : Forces 13 101 9 [1,2,0,5,8,6,0,7,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step51402 : Forces 13 101 10 [1,2,0,5,0,6,8,7,0,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step51403 : Forces 13 101 10 [1,2,9,5,0,6,8,7,0,0,0,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step51404 : Forces 13 101 10 [1,2,0,5,9,6,8,7,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step51405 : Forces 13 101 10 [1,2,0,5,0,6,8,7,9,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step51406 : Forces 13 101 10 [1,2,0,5,0,6,8,7,0,9,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step102294 : Forces 13 101 11 [1,2,0,5,0,6,8,7,0,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102295 : Forces 13 101 11 [1,2,10,5,0,6,8,7,0,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102296 : Forces 13 101 11 [1,2,0,5,10,6,8,7,0,0,9,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102297 : Forces 13 101 11 [1,2,0,5,0,6,8,7,10,0,9,4] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step168465 : Forces 13 101 12 [1,2,0,5,0,6,8,7,0,10,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168466 : Forces 13 101 12 [1,2,11,5,0,6,8,7,0,10,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168467 : Forces 13 101 12 [1,2,0,5,11,6,8,7,0,10,9,4] [] Required := by
  refine priced 9997 [(417,p 0x1931281693894984a4a34618830c2),(416,p 0xc98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step168468 : Forces 13 101 12 [1,2,0,5,0,6,8,7,11,10,9,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step102298 : Forces 13 101 11 [1,2,0,5,0,6,8,7,0,10,9,4] [] Required := by
  refine splitGap ?_ step168465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168466⟩, True.intro⟩, step168467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51407 : Forces 13 101 10 [1,2,0,5,0,6,8,7,0,0,9,4] [] Required := by
  refine splitGap ?_ step102294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102295⟩, True.intro⟩, step102296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102297⟩, step102298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23050 : Forces 13 101 9 [1,2,0,5,0,6,8,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step51402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51403⟩, True.intro⟩, step51404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51405⟩, step51406⟩, step51407⟩, True.intro⟩
  decide +kernel

theorem step23051 : Forces 13 101 9 [1,2,0,5,0,6,0,7,8,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step51408 : Forces 13 101 10 [1,2,0,5,0,6,0,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51409 : Forces 13 101 10 [1,2,9,5,0,6,0,7,0,8,0,4] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step51410 : Forces 13 101 10 [1,2,0,5,9,6,0,7,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step51411 : Forces 13 101 10 [1,2,0,5,0,6,9,7,0,8,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51412 : Forces 13 101 10 [1,2,0,5,0,6,0,7,9,8,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step102299 : Forces 13 101 11 [1,2,0,5,0,6,0,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102300 : Forces 13 101 11 [1,2,10,5,0,6,0,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102301 : Forces 13 101 11 [1,2,0,5,10,6,0,7,0,8,9,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102302 : Forces 13 101 11 [1,2,0,5,0,6,10,7,0,8,9,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102303 : Forces 13 101 11 [1,2,0,5,0,6,0,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51413 : Forces 13 101 10 [1,2,0,5,0,6,0,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step102299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102300⟩, True.intro⟩, step102301⟩, True.intro⟩, step102302⟩, True.intro⟩, step102303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23052 : Forces 13 101 9 [1,2,0,5,0,6,0,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step51408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51409⟩, True.intro⟩, step51410⟩, True.intro⟩, step51411⟩, True.intro⟩, step51412⟩, True.intro⟩, step51413⟩, True.intro⟩
  decide +kernel

theorem step51414 : Forces 13 101 10 [1,2,0,5,0,6,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51415 : Forces 13 101 10 [1,2,9,5,0,6,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51416 : Forces 13 101 10 [1,2,0,5,9,6,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step102304 : Forces 13 101 11 [1,2,0,5,0,6,9,7,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102305 : Forces 13 101 11 [1,2,10,5,0,6,9,7,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102306 : Forces 13 101 11 [1,2,0,5,10,6,9,7,0,0,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step102307 : Forces 13 101 11 [1,2,0,5,0,6,9,7,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step102308 : Forces 13 101 11 [1,2,0,5,0,6,9,7,0,10,8,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step51417 : Forces 13 101 10 [1,2,0,5,0,6,9,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step102304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102305⟩, True.intro⟩, step102306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102307⟩, step102308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102309 : Forces 13 101 11 [1,2,0,5,0,6,0,7,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102310 : Forces 13 101 11 [1,2,10,5,0,6,0,7,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102311 : Forces 13 101 11 [1,2,0,5,10,6,0,7,9,0,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step102312 : Forces 13 101 11 [1,2,0,5,0,6,10,7,9,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step102313 : Forces 13 101 11 [1,2,0,5,0,6,0,7,9,10,8,4] [] Required := by
  refine priced 10000 [(208,p 0x1524e622394834618830c2),(417,p 0x1524e62239482c518828c2),(625,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51418 : Forces 13 101 10 [1,2,0,5,0,6,0,7,9,0,8,4] [] Required := by
  refine splitGap ?_ step102309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102310⟩, True.intro⟩, step102311⟩, True.intro⟩, step102312⟩, True.intro⟩, True.intro⟩, step102313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102314 : Forces 13 101 11 [1,2,0,5,0,6,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102315 : Forces 13 101 11 [1,2,10,5,0,6,0,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102316 : Forces 13 101 11 [1,2,0,5,10,6,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102317 : Forces 13 101 11 [1,2,0,5,0,6,10,7,0,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102318 : Forces 13 101 11 [1,2,0,5,0,6,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51419 : Forces 13 101 10 [1,2,0,5,0,6,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step102314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102315⟩, True.intro⟩, step102316⟩, True.intro⟩, step102317⟩, True.intro⟩, step102318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23053 : Forces 13 101 9 [1,2,0,5,0,6,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step51414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51415⟩, True.intro⟩, step51416⟩, True.intro⟩, step51417⟩, True.intro⟩, step51418⟩, step51419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10681 : Forces 13 101 8 [1,2,0,5,0,6,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23048⟩, True.intro⟩, step23049⟩, True.intro⟩, step23050⟩, True.intro⟩, step23051⟩, step23052⟩, step23053⟩, True.intro⟩
  decide +kernel

theorem step23054 : Forces 13 101 9 [1,2,0,5,0,6,0,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23055 : Forces 13 101 9 [1,2,8,5,0,6,0,0,7,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65931493299273111ca40a51852882942),(1,p 0xcb262924d320e61e3148),(1,p 0x3262944d11ce61a2948)] ?_
  decide +kernel

theorem step23056 : Forces 13 101 9 [1,2,0,5,8,6,0,0,7,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step23057 : Forces 13 101 9 [1,2,0,5,0,6,8,0,7,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23058 : Forces 13 101 9 [1,2,0,5,0,6,0,8,7,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23059 : Forces 13 101 9 [1,2,0,5,0,6,0,0,7,8,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step51420 : Forces 13 101 10 [1,2,0,5,0,6,0,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51421 : Forces 13 101 10 [1,2,9,5,0,6,0,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51422 : Forces 13 101 10 [1,2,0,5,9,6,0,0,7,0,8,4] [] Required := by
  refine priced 10002 [(139,p 0x19314932b94730939441c834618830c2),(417,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2),(278,p 0x5294)] ?_
  decide +kernel

theorem step51423 : Forces 13 101 10 [1,2,0,5,0,6,9,0,7,0,8,4] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step102319 : Forces 13 101 11 [1,2,0,5,0,6,0,9,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102320 : Forces 13 101 11 [1,2,10,5,0,6,0,9,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102321 : Forces 13 101 11 [1,2,0,5,10,6,0,9,7,0,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step102322 : Forces 13 101 11 [1,2,0,5,0,6,10,9,7,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step102323 : Forces 13 101 11 [1,2,0,5,0,6,0,9,7,10,8,4] [] Required := by
  refine priced 10000 [(208,p 0x1524e622394834618830c2),(417,p 0x1524e62239482c518828c2),(625,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51424 : Forces 13 101 10 [1,2,0,5,0,6,0,9,7,0,8,4] [] Required := by
  refine splitGap ?_ step102319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102320⟩, True.intro⟩, step102321⟩, True.intro⟩, step102322⟩, True.intro⟩, True.intro⟩, step102323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102324 : Forces 13 101 11 [1,2,0,5,0,6,0,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102325 : Forces 13 101 11 [1,2,10,5,0,6,0,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102326 : Forces 13 101 11 [1,2,0,5,10,6,0,0,7,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102327 : Forces 13 101 11 [1,2,0,5,0,6,10,0,7,9,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step102328 : Forces 13 101 11 [1,2,0,5,0,6,0,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51425 : Forces 13 101 10 [1,2,0,5,0,6,0,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step102324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102325⟩, True.intro⟩, step102326⟩, True.intro⟩, step102327⟩, step102328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23060 : Forces 13 101 9 [1,2,0,5,0,6,0,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step51420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51421⟩, True.intro⟩, step51422⟩, True.intro⟩, step51423⟩, step51424⟩, True.intro⟩, step51425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10682 : Forces 13 101 8 [1,2,0,5,0,6,0,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23055⟩, True.intro⟩, step23056⟩, True.intro⟩, step23057⟩, step23058⟩, True.intro⟩, step23059⟩, step23060⟩, True.intro⟩
  decide +kernel

theorem step23061 : Forces 13 101 9 [1,2,0,5,0,6,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23062 : Forces 13 101 9 [1,2,8,5,0,6,0,0,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step23063 : Forces 13 101 9 [1,2,0,5,8,6,0,0,0,7,0,4] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step51426 : Forces 13 101 10 [1,2,0,5,0,6,8,0,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51427 : Forces 13 101 10 [1,2,9,5,0,6,8,0,0,7,0,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step51428 : Forces 13 101 10 [1,2,0,5,9,6,8,0,0,7,0,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step102329 : Forces 13 101 11 [1,2,0,5,0,6,8,9,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102330 : Forces 13 101 11 [1,2,10,5,0,6,8,9,0,7,0,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step102331 : Forces 13 101 11 [1,2,0,5,10,6,8,9,0,7,0,4] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step102332 : Forces 13 101 11 [1,2,0,5,0,6,8,9,10,7,0,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102333 : Forces 13 101 11 [1,2,0,5,0,6,8,9,0,7,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step51429 : Forces 13 101 10 [1,2,0,5,0,6,8,9,0,7,0,4] [] Required := by
  refine splitGap ?_ step102329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102330⟩, True.intro⟩, step102331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102332⟩, True.intro⟩, step102333⟩, True.intro⟩
  decide +kernel

theorem step51430 : Forces 13 101 10 [1,2,0,5,0,6,8,0,9,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step102334 : Forces 13 101 11 [1,2,0,5,0,6,8,0,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102335 : Forces 13 101 11 [1,2,10,5,0,6,8,0,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102336 : Forces 13 101 11 [1,2,0,5,10,6,8,0,0,7,9,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step168469 : Forces 13 101 12 [1,2,0,5,0,6,8,10,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168470 : Forces 13 101 12 [1,2,11,5,0,6,8,10,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168471 : Forces 13 101 12 [1,2,0,5,11,6,8,10,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step168472 : Forces 13 101 12 [1,2,0,5,0,6,8,10,11,7,9,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step102337 : Forces 13 101 11 [1,2,0,5,0,6,8,10,0,7,9,4] [] Required := by
  refine splitGap ?_ step168469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168470⟩, True.intro⟩, step168471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102338 : Forces 13 101 11 [1,2,0,5,0,6,8,0,10,7,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51431 : Forces 13 101 10 [1,2,0,5,0,6,8,0,0,7,9,4] [] Required := by
  refine splitGap ?_ step102334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102335⟩, True.intro⟩, step102336⟩, True.intro⟩, True.intro⟩, step102337⟩, step102338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23064 : Forces 13 101 9 [1,2,0,5,0,6,8,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step51426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51427⟩, True.intro⟩, step51428⟩, True.intro⟩, True.intro⟩, step51429⟩, step51430⟩, True.intro⟩, step51431⟩, True.intro⟩
  decide +kernel

theorem step51432 : Forces 13 101 10 [1,2,0,5,0,6,0,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51433 : Forces 13 101 10 [1,2,9,5,0,6,0,8,0,7,0,4] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step51434 : Forces 13 101 10 [1,2,0,5,9,6,0,8,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step51435 : Forces 13 101 10 [1,2,0,5,0,6,9,8,0,7,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51436 : Forces 13 101 10 [1,2,0,5,0,6,0,8,9,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step102339 : Forces 13 101 11 [1,2,0,5,0,6,0,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102340 : Forces 13 101 11 [1,2,10,5,0,6,0,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102341 : Forces 13 101 11 [1,2,0,5,10,6,0,8,0,7,9,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step102342 : Forces 13 101 11 [1,2,0,5,0,6,10,8,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102343 : Forces 13 101 11 [1,2,0,5,0,6,0,8,10,7,9,4] [] Required := by
  refine priced 10000 [(208,p 0x1524e622394834618830c2),(417,p 0x1524e62239482c518828c2),(625,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51437 : Forces 13 101 10 [1,2,0,5,0,6,0,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step102339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102340⟩, True.intro⟩, step102341⟩, True.intro⟩, step102342⟩, True.intro⟩, step102343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23065 : Forces 13 101 9 [1,2,0,5,0,6,0,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step51432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51433⟩, True.intro⟩, step51434⟩, True.intro⟩, step51435⟩, True.intro⟩, step51436⟩, True.intro⟩, step51437⟩, True.intro⟩
  decide +kernel

theorem step23066 : Forces 13 101 9 [1,2,0,5,0,6,0,0,8,7,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step51438 : Forces 13 101 10 [1,2,0,5,0,6,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51439 : Forces 13 101 10 [1,2,9,5,0,6,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51440 : Forces 13 101 10 [1,2,0,5,9,6,0,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step51441 : Forces 13 101 10 [1,2,0,5,0,6,9,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102344 : Forces 13 101 11 [1,2,0,5,0,6,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102345 : Forces 13 101 11 [1,2,10,5,0,6,0,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102346 : Forces 13 101 11 [1,2,0,5,10,6,0,9,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102347 : Forces 13 101 11 [1,2,0,5,0,6,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step102348 : Forces 13 101 11 [1,2,0,5,0,6,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51442 : Forces 13 101 10 [1,2,0,5,0,6,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step102344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102345⟩, True.intro⟩, step102346⟩, True.intro⟩, step102347⟩, True.intro⟩, step102348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102349 : Forces 13 101 11 [1,2,0,5,0,6,0,0,9,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102350 : Forces 13 101 11 [1,2,10,5,0,6,0,0,9,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102351 : Forces 13 101 11 [1,2,0,5,10,6,0,0,9,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102352 : Forces 13 101 11 [1,2,0,5,0,6,10,0,9,7,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step102353 : Forces 13 101 11 [1,2,0,5,0,6,0,10,9,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51443 : Forces 13 101 10 [1,2,0,5,0,6,0,0,9,7,8,4] [] Required := by
  refine splitGap ?_ step102349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102350⟩, True.intro⟩, step102351⟩, True.intro⟩, step102352⟩, step102353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23067 : Forces 13 101 9 [1,2,0,5,0,6,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step51438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51439⟩, True.intro⟩, step51440⟩, True.intro⟩, step51441⟩, step51442⟩, step51443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10683 : Forces 13 101 8 [1,2,0,5,0,6,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23062⟩, True.intro⟩, step23063⟩, True.intro⟩, step23064⟩, step23065⟩, step23066⟩, True.intro⟩, step23067⟩, True.intro⟩
  decide +kernel

end Pure13L101

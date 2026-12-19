import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8977 : Forces 13 101 7 [2,1,0,5,6,0,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(370,p 0x196596534c831439882c518828c2),(741,p 0x196595d344831439882c518828c2),(370,p 0xcae9a279a318a)] ?_
  decide +kernel

theorem step19704 : Forces 13 101 8 [2,1,0,5,0,6,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step19705 : Forces 13 101 8 [2,1,7,5,0,6,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step19706 : Forces 13 101 8 [2,1,0,5,7,6,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(833,p 0xcb2cb2a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step19707 : Forces 13 101 8 [2,1,0,5,0,6,7,0,0,0,0,4] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step44262 : Forces 13 101 9 [2,1,0,5,0,6,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44263 : Forces 13 101 9 [2,1,8,5,0,6,0,7,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step44264 : Forces 13 101 9 [2,1,0,5,8,6,0,7,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44265 : Forces 13 101 9 [2,1,0,5,0,6,8,7,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44266 : Forces 13 101 9 [2,1,0,5,0,6,0,7,8,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x659314918a41324e62239482c518828c2),(417,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step44267 : Forces 13 101 9 [2,1,0,5,0,6,0,7,0,8,0,4] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c98941728e622414834618830c2),(238,p 0x64c5a8c96941320e61e314824418820c2),(238,p 0x64c5a8a94941120e61e314824418820c2),(238,p 0x64c5a8a94941120e61a314824418820c2),(239,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91253 : Forces 13 101 10 [2,1,0,5,0,6,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91254 : Forces 13 101 10 [2,1,9,5,0,6,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91255 : Forces 13 101 10 [2,1,0,5,9,6,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91256 : Forces 13 101 10 [2,1,0,5,0,6,9,7,0,0,8,4] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a05a4e292622414834618830c2),(606,p 0xcae525025271e314824418820c2),(151,p 0x65525281a314824418820c2)] ?_
  decide +kernel

theorem step91257 : Forces 13 101 10 [2,1,0,5,0,6,0,7,9,0,8,4] [] Required := by
  refine priced 10003 [(546,p 0x19314918a41728e622414834618830c2),(29,p 0x19314918a41524e622414834618830c2),(402,p 0x19314914a41320e61a314824418820c2),(115,p 0xb94a49320e61a294824418820c2)] ?_
  decide +kernel

theorem step154801 : Forces 13 101 11 [2,1,0,5,0,6,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154802 : Forces 13 101 11 [2,1,10,5,0,6,0,7,0,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step154803 : Forces 13 101 11 [2,1,0,5,10,6,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step154804 : Forces 13 101 11 [2,1,0,5,0,6,10,7,0,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step154805 : Forces 13 101 11 [2,1,0,5,0,6,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91258 : Forces 13 101 10 [2,1,0,5,0,6,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step154801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154802⟩, True.intro⟩, step154803⟩, True.intro⟩, step154804⟩, True.intro⟩, step154805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44268 : Forces 13 101 9 [2,1,0,5,0,6,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step91253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91254⟩, True.intro⟩, step91255⟩, True.intro⟩, step91256⟩, True.intro⟩, step91257⟩, step91258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19708 : Forces 13 101 8 [2,1,0,5,0,6,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44263⟩, True.intro⟩, step44264⟩, True.intro⟩, step44265⟩, True.intro⟩, step44266⟩, step44267⟩, step44268⟩, True.intro⟩
  decide +kernel

theorem step19709 : Forces 13 101 8 [2,1,0,5,0,6,0,0,7,0,0,4] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step44269 : Forces 13 101 9 [2,1,0,5,0,6,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44270 : Forces 13 101 9 [2,1,8,5,0,6,0,0,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step44271 : Forces 13 101 9 [2,1,0,5,8,6,0,0,0,7,0,4] [] Required := by
  refine priced 33 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x64c5a8cae992730839439c82c518828c2),(1,p 0x3262d455144739839ca1c318818c2)] ?_
  decide +kernel

theorem step44272 : Forces 13 101 9 [2,1,0,5,0,6,8,0,0,7,0,4] [] Required := by
  refine priced 9997 [(185,p 0x64c5a8cb25a0e290622414834618830c2),(926,p 0x64c5a8caa4a0e21061e394824418820c2),(370,p 0x64c5a8aa6420e21061e314824418820c2),(371,p 0xb5ac4210)] ?_
  decide +kernel

theorem step44273 : Forces 13 101 9 [2,1,0,5,0,6,0,8,0,7,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step44274 : Forces 13 101 9 [2,1,0,5,0,6,0,0,8,7,0,4] [] Required := by
  refine priced 10002 [(408,p 0x64c5a862d265524e622394834618828c2),(102,p 0x64c5a862d25d320e61e394824418820c2),(612,p 0x64c5a862d255320e61e394824418820c2),(102,p 0x64c5a862d255320e61a314824418820c2),(103,p 0x64c5a862d255120e61a314824418820c2)] ?_
  decide +kernel

theorem step91259 : Forces 13 101 10 [2,1,0,5,0,6,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91260 : Forces 13 101 10 [2,1,9,5,0,6,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91261 : Forces 13 101 10 [2,1,0,5,9,6,0,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step91262 : Forces 13 101 10 [2,1,0,5,0,6,9,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154806 : Forces 13 101 11 [2,1,0,5,0,6,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154807 : Forces 13 101 11 [2,1,10,5,0,6,0,9,0,7,8,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step154808 : Forces 13 101 11 [2,1,0,5,10,6,0,9,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154809 : Forces 13 101 11 [2,1,0,5,0,6,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step154810 : Forces 13 101 11 [2,1,0,5,0,6,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91263 : Forces 13 101 10 [2,1,0,5,0,6,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step154806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154807⟩, True.intro⟩, step154808⟩, True.intro⟩, step154809⟩, True.intro⟩, step154810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91264 : Forces 13 101 10 [2,1,0,5,0,6,0,0,9,7,8,4] [] Required := by
  refine priced 10004 [(132,p 0x65728e622414834618830c2),(263,p 0x65524e622394834618828c2),(658,p 0x55320e61e394824418820c2),(263,p 0x55120e61a314824418820c2)] ?_
  decide +kernel

theorem step44275 : Forces 13 101 9 [2,1,0,5,0,6,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91260⟩, True.intro⟩, step91261⟩, True.intro⟩, step91262⟩, step91263⟩, step91264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19710 : Forces 13 101 8 [2,1,0,5,0,6,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44270⟩, True.intro⟩, step44271⟩, True.intro⟩, step44272⟩, step44273⟩, step44274⟩, True.intro⟩, step44275⟩, True.intro⟩
  decide +kernel

theorem step44276 : Forces 13 101 9 [2,1,0,5,0,6,0,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44277 : Forces 13 101 9 [2,1,8,5,0,6,0,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44278 : Forces 13 101 9 [2,1,0,5,8,6,0,0,0,0,7,4] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step91265 : Forces 13 101 10 [2,1,0,5,0,6,8,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91266 : Forces 13 101 10 [2,1,9,5,0,6,8,0,0,0,7,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step91267 : Forces 13 101 10 [2,1,0,5,9,6,8,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step154811 : Forces 13 101 11 [2,1,0,5,0,6,8,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154812 : Forces 13 101 11 [2,1,10,5,0,6,8,9,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154813 : Forces 13 101 11 [2,1,0,5,10,6,8,9,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step154814 : Forces 13 101 11 [2,1,0,5,0,6,8,9,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step154815 : Forces 13 101 11 [2,1,0,5,0,6,8,9,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step91268 : Forces 13 101 10 [2,1,0,5,0,6,8,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step154811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154812⟩, True.intro⟩, step154813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154814⟩, step154815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91269 : Forces 13 101 10 [2,1,0,5,0,6,8,0,9,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154816 : Forces 13 101 11 [2,1,0,5,0,6,8,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154817 : Forces 13 101 11 [2,1,10,5,0,6,8,0,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154818 : Forces 13 101 11 [2,1,0,5,10,6,8,0,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step332285 : Forces 13 101 13 [2,1,0,5,0,6,8,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332286 : Forces 13 101 13 [2,1,12,5,0,6,8,10,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step332287 : Forces 13 101 13 [2,1,0,5,12,6,8,10,0,9,7,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step332288 : Forces 13 101 13 [2,1,0,5,0,6,8,10,12,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step236732 : Forces 13 101 12 [2,1,0,5,0,6,8,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step332285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332286⟩, True.intro⟩, step332287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154819 : Forces 13 101 11 [2,1,0,5,0,6,8,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step236732
  decide +kernel

theorem step154820 : Forces 13 101 11 [2,1,0,5,0,6,8,0,10,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91270 : Forces 13 101 10 [2,1,0,5,0,6,8,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step154816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154817⟩, True.intro⟩, step154818⟩, True.intro⟩, True.intro⟩, step154819⟩, step154820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44279 : Forces 13 101 9 [2,1,0,5,0,6,8,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step91265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91266⟩, True.intro⟩, step91267⟩, True.intro⟩, True.intro⟩, step91268⟩, step91269⟩, step91270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91271 : Forces 13 101 10 [2,1,0,5,0,6,0,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91272 : Forces 13 101 10 [2,1,9,5,0,6,0,8,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step91273 : Forces 13 101 10 [2,1,0,5,9,6,0,8,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step154821 : Forces 13 101 11 [2,1,0,5,0,6,9,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154822 : Forces 13 101 11 [2,1,10,5,0,6,9,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154823 : Forces 13 101 11 [2,1,0,5,10,6,9,8,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step154824 : Forces 13 101 11 [2,1,0,5,0,6,9,8,10,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step154825 : Forces 13 101 11 [2,1,0,5,0,6,9,8,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step91274 : Forces 13 101 10 [2,1,0,5,0,6,9,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step154821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154822⟩, True.intro⟩, step154823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154824⟩, step154825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154826 : Forces 13 101 11 [2,1,0,5,0,6,0,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154827 : Forces 13 101 11 [2,1,10,5,0,6,0,8,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154828 : Forces 13 101 11 [2,1,0,5,10,6,0,8,9,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step154829 : Forces 13 101 11 [2,1,0,5,0,6,10,8,9,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step154830 : Forces 13 101 11 [2,1,0,5,0,6,0,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91275 : Forces 13 101 10 [2,1,0,5,0,6,0,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step154826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154827⟩, True.intro⟩, step154828⟩, True.intro⟩, step154829⟩, True.intro⟩, True.intro⟩, step154830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154831 : Forces 13 101 11 [2,1,0,5,0,6,0,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154832 : Forces 13 101 11 [2,1,10,5,0,6,0,8,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154833 : Forces 13 101 11 [2,1,0,5,10,6,0,8,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step154834 : Forces 13 101 11 [2,1,0,5,0,6,10,8,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step154835 : Forces 13 101 11 [2,1,0,5,0,6,0,8,10,9,7,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step91276 : Forces 13 101 10 [2,1,0,5,0,6,0,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step154831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154832⟩, True.intro⟩, step154833⟩, True.intro⟩, step154834⟩, True.intro⟩, step154835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44280 : Forces 13 101 9 [2,1,0,5,0,6,0,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step91271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91272⟩, True.intro⟩, step91273⟩, True.intro⟩, step91274⟩, True.intro⟩, step91275⟩, step91276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91277 : Forces 13 101 10 [2,1,0,5,0,6,0,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91278 : Forces 13 101 10 [2,1,9,5,0,6,0,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step91279 : Forces 13 101 10 [2,1,0,5,9,6,0,0,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step91280 : Forces 13 101 10 [2,1,0,5,0,6,9,0,8,0,7,4] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step154836 : Forces 13 101 11 [2,1,0,5,0,6,0,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154837 : Forces 13 101 11 [2,1,10,5,0,6,0,9,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154838 : Forces 13 101 11 [2,1,0,5,10,6,0,9,8,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step154839 : Forces 13 101 11 [2,1,0,5,0,6,10,9,8,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294722414834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step154840 : Forces 13 101 11 [2,1,0,5,0,6,0,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91281 : Forces 13 101 10 [2,1,0,5,0,6,0,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step154836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154837⟩, True.intro⟩, step154838⟩, True.intro⟩, step154839⟩, True.intro⟩, True.intro⟩, step154840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91282 : Forces 13 101 10 [2,1,0,5,0,6,0,0,8,9,7,4] [] Required := by
  refine priced 10002 [(385,p 0x65524e622394834618828c2),(192,p 0x5d320e61e394824418820c2),(385,p 0x55320e61e394824418820c2),(192,p 0x55320e61e314824418820c2),(192,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step44281 : Forces 13 101 9 [2,1,0,5,0,6,0,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step91277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91278⟩, True.intro⟩, step91279⟩, True.intro⟩, step91280⟩, step91281⟩, True.intro⟩, step91282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91283 : Forces 13 101 10 [2,1,0,5,0,6,0,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91284 : Forces 13 101 10 [2,1,9,5,0,6,0,0,0,8,7,4] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step91285 : Forces 13 101 10 [2,1,0,5,9,6,0,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step91286 : Forces 13 101 10 [2,1,0,5,0,6,9,0,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154841 : Forces 13 101 11 [2,1,0,5,0,6,0,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154842 : Forces 13 101 11 [2,1,10,5,0,6,0,9,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154843 : Forces 13 101 11 [2,1,0,5,10,6,0,9,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154844 : Forces 13 101 11 [2,1,0,5,0,6,10,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step154845 : Forces 13 101 11 [2,1,0,5,0,6,0,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91287 : Forces 13 101 10 [2,1,0,5,0,6,0,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step154841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154842⟩, True.intro⟩, step154843⟩, True.intro⟩, step154844⟩, True.intro⟩, step154845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91288 : Forces 13 101 10 [2,1,0,5,0,6,0,0,9,8,7,4] [] Required := by
  refine priced 10002 [(385,p 0x65524e622394834618828c2),(192,p 0x5d320e61e394824418820c2),(385,p 0x55320e61e394824418820c2),(192,p 0x55320e61e314824418820c2),(192,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step44282 : Forces 13 101 9 [2,1,0,5,0,6,0,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step91283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91284⟩, True.intro⟩, step91285⟩, True.intro⟩, step91286⟩, step91287⟩, step91288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19711 : Forces 13 101 8 [2,1,0,5,0,6,0,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step44276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44277⟩, True.intro⟩, step44278⟩, True.intro⟩, step44279⟩, step44280⟩, step44281⟩, step44282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8978 : Forces 13 101 7 [2,1,0,5,0,6,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19705⟩, True.intro⟩, step19706⟩, True.intro⟩, step19707⟩, step19708⟩, step19709⟩, step19710⟩, step19711⟩, True.intro⟩
  decide +kernel

end Pure13L101

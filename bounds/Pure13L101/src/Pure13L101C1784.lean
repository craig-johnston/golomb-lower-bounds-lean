import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19792 : Forces 13 101 8 [2,1,0,6,0,5,0,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step19793 : Forces 13 101 8 [2,1,7,6,0,5,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step19794 : Forces 13 101 8 [2,1,0,6,7,5,0,0,0,0,0,4] [] Required := by
  refine priced 42 [(2,p 0xcb2cb2a92730839441c834618830c2),(2,p 0xcb2cae992730839439c82c518828c2),(1,p 0x65525291e39cc)] ?_
  decide +kernel

theorem step19795 : Forces 13 101 8 [2,1,0,6,0,5,7,0,0,0,0,4] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step44542 : Forces 13 101 9 [2,1,0,6,0,5,0,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44543 : Forces 13 101 9 [2,1,8,6,0,5,0,7,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step44544 : Forces 13 101 9 [2,1,0,6,8,5,0,7,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44545 : Forces 13 101 9 [2,1,0,6,0,5,8,7,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44546 : Forces 13 101 9 [2,1,0,6,0,5,0,7,8,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x659314918a41528e622394834618830c2),(371,p 0x659314918a41324e62239482c518828c2),(370,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step44547 : Forces 13 101 9 [2,1,0,6,0,5,0,7,0,8,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step91823 : Forces 13 101 10 [2,1,0,6,0,5,0,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91824 : Forces 13 101 10 [2,1,9,6,0,5,0,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91825 : Forces 13 101 10 [2,1,0,6,9,5,0,7,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91826 : Forces 13 101 10 [2,1,0,6,0,5,9,7,0,0,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e292622414834618830c2),(833,p 0xcae525025271e314824418820c2)] ?_
  decide +kernel

theorem step91827 : Forces 13 101 10 [2,1,0,6,0,5,0,7,9,0,8,4] [] Required := by
  refine priced 204 [(9,p 0x19314918a41728e626414834618830c2),(1,p 0x19314918a41524e622394834618830c2),(2,p 0x19314914a41320e61a314824418820c2),(10,p 0x192d4914a41320e61a314824418820c2),(2,p 0x192d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step155167 : Forces 13 101 11 [2,1,0,6,0,5,0,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155168 : Forces 13 101 11 [2,1,10,6,0,5,0,7,0,9,8,4] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step155169 : Forces 13 101 11 [2,1,0,6,10,5,0,7,0,9,8,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step155170 : Forces 13 101 11 [2,1,0,6,0,5,10,7,0,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step155171 : Forces 13 101 11 [2,1,0,6,0,5,0,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91828 : Forces 13 101 10 [2,1,0,6,0,5,0,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step155167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155168⟩, True.intro⟩, step155169⟩, True.intro⟩, step155170⟩, True.intro⟩, step155171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44548 : Forces 13 101 9 [2,1,0,6,0,5,0,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step91823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91824⟩, True.intro⟩, step91825⟩, True.intro⟩, step91826⟩, True.intro⟩, step91827⟩, step91828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19796 : Forces 13 101 8 [2,1,0,6,0,5,0,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44543⟩, True.intro⟩, step44544⟩, True.intro⟩, step44545⟩, True.intro⟩, step44546⟩, step44547⟩, step44548⟩, True.intro⟩
  decide +kernel

theorem step19797 : Forces 13 101 8 [2,1,0,6,0,5,0,0,7,0,0,4] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step44549 : Forces 13 101 9 [2,1,0,6,0,5,0,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44550 : Forces 13 101 9 [2,1,8,6,0,5,0,0,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step44551 : Forces 13 101 9 [2,1,0,6,8,5,0,0,0,7,0,4] [] Required := by
  refine priced 10002 [(533,p 0x64c5a8cb2a94730839441c834618830c2),(134,p 0x64c5a8caa990730739439c82c518828c2),(266,p 0x64c5a8caa990730739439c824418820c2),(134,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step44552 : Forces 13 101 9 [2,1,0,6,0,5,8,0,0,7,0,4] [] Required := by
  refine priced 9997 [(185,p 0x64c5a8cb25a0e290622414834618830c2),(926,p 0x64c5a8caa4a0e21061e394824418820c2),(370,p 0x64c5a8aa6420e21061e314824418820c2),(371,p 0xb5ac4210)] ?_
  decide +kernel

theorem step44553 : Forces 13 101 9 [2,1,0,6,0,5,0,8,0,7,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step44554 : Forces 13 101 9 [2,1,0,6,0,5,0,0,8,7,0,4] [] Required := by
  refine priced 10002 [(408,p 0x64c5a862d265524e622394834618828c2),(102,p 0x64c5a862d25d320e61e394824418820c2),(612,p 0x64c5a862d255320e61e394824418820c2),(102,p 0x64c5a862d255320e61a314824418820c2),(103,p 0x64c5a862d255120e61a314824418820c2)] ?_
  decide +kernel

theorem step91829 : Forces 13 101 10 [2,1,0,6,0,5,0,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91830 : Forces 13 101 10 [2,1,9,6,0,5,0,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91831 : Forces 13 101 10 [2,1,0,6,9,5,0,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155172 : Forces 13 101 11 [2,1,0,6,0,5,9,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155173 : Forces 13 101 11 [2,1,10,6,0,5,9,0,0,7,8,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step155174 : Forces 13 101 11 [2,1,0,6,10,5,9,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155175 : Forces 13 101 11 [2,1,0,6,0,5,9,10,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155176 : Forces 13 101 11 [2,1,0,6,0,5,9,0,10,7,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91832 : Forces 13 101 10 [2,1,0,6,0,5,9,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step155172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155173⟩, True.intro⟩, step155174⟩, True.intro⟩, True.intro⟩, step155175⟩, step155176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155177 : Forces 13 101 11 [2,1,0,6,0,5,0,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155178 : Forces 13 101 11 [2,1,10,6,0,5,0,9,0,7,8,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step155179 : Forces 13 101 11 [2,1,0,6,10,5,0,9,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155180 : Forces 13 101 11 [2,1,0,6,0,5,10,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155181 : Forces 13 101 11 [2,1,0,6,0,5,0,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91833 : Forces 13 101 10 [2,1,0,6,0,5,0,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step155177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155178⟩, True.intro⟩, step155179⟩, True.intro⟩, step155180⟩, True.intro⟩, step155181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91834 : Forces 13 101 10 [2,1,0,6,0,5,0,0,9,7,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44555 : Forces 13 101 9 [2,1,0,6,0,5,0,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91830⟩, True.intro⟩, step91831⟩, True.intro⟩, step91832⟩, step91833⟩, step91834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19798 : Forces 13 101 8 [2,1,0,6,0,5,0,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44550⟩, True.intro⟩, step44551⟩, True.intro⟩, step44552⟩, step44553⟩, step44554⟩, True.intro⟩, step44555⟩, True.intro⟩
  decide +kernel

theorem step44556 : Forces 13 101 9 [2,1,0,6,0,5,0,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44557 : Forces 13 101 9 [2,1,8,6,0,5,0,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44558 : Forces 13 101 9 [2,1,0,6,8,5,0,0,0,0,7,4] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step91835 : Forces 13 101 10 [2,1,0,6,0,5,8,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91836 : Forces 13 101 10 [2,1,9,6,0,5,8,0,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step91837 : Forces 13 101 10 [2,1,0,6,9,5,8,0,0,0,7,4] [] Required := by
  refine priced 9999 [(333,p 0x196592907128309414420834618830c2),(667,p 0xcb2a928388418420a2c518828c2),(1000,p 0xba64210)] ?_
  decide +kernel

theorem step155182 : Forces 13 101 11 [2,1,0,6,0,5,8,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155183 : Forces 13 101 11 [2,1,10,6,0,5,8,9,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155184 : Forces 13 101 11 [2,1,0,6,10,5,8,9,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155185 : Forces 13 101 11 [2,1,0,6,0,5,8,9,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step155186 : Forces 13 101 11 [2,1,0,6,0,5,8,9,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step91838 : Forces 13 101 10 [2,1,0,6,0,5,8,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step155182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155183⟩, True.intro⟩, step155184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155185⟩, step155186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91839 : Forces 13 101 10 [2,1,0,6,0,5,8,0,9,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155187 : Forces 13 101 11 [2,1,0,6,0,5,8,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155188 : Forces 13 101 11 [2,1,10,6,0,5,8,0,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155189 : Forces 13 101 11 [2,1,0,6,10,5,8,0,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step332577 : Forces 13 101 13 [2,1,0,6,0,5,8,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332578 : Forces 13 101 13 [2,1,12,6,0,5,8,10,0,9,7,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step332579 : Forces 13 101 13 [2,1,0,6,12,5,8,10,0,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step332580 : Forces 13 101 13 [2,1,0,6,0,5,8,10,12,9,7,4] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237097 : Forces 13 101 12 [2,1,0,6,0,5,8,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step332577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332578⟩, True.intro⟩, step332579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155190 : Forces 13 101 11 [2,1,0,6,0,5,8,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237097
  decide +kernel

theorem step155191 : Forces 13 101 11 [2,1,0,6,0,5,8,0,10,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91840 : Forces 13 101 10 [2,1,0,6,0,5,8,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step155187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155188⟩, True.intro⟩, step155189⟩, True.intro⟩, True.intro⟩, step155190⟩, step155191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44559 : Forces 13 101 9 [2,1,0,6,0,5,8,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step91835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91836⟩, True.intro⟩, step91837⟩, True.intro⟩, True.intro⟩, step91838⟩, step91839⟩, step91840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91841 : Forces 13 101 10 [2,1,0,6,0,5,0,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91842 : Forces 13 101 10 [2,1,9,6,0,5,0,8,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step91843 : Forces 13 101 10 [2,1,0,6,9,5,0,8,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155192 : Forces 13 101 11 [2,1,0,6,0,5,9,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155193 : Forces 13 101 11 [2,1,10,6,0,5,9,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155194 : Forces 13 101 11 [2,1,0,6,10,5,9,8,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155195 : Forces 13 101 11 [2,1,0,6,0,5,9,8,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step155196 : Forces 13 101 11 [2,1,0,6,0,5,9,8,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step91844 : Forces 13 101 10 [2,1,0,6,0,5,9,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step155192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155193⟩, True.intro⟩, step155194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155195⟩, step155196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155197 : Forces 13 101 11 [2,1,0,6,0,5,0,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155198 : Forces 13 101 11 [2,1,10,6,0,5,0,8,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155199 : Forces 13 101 11 [2,1,0,6,10,5,0,8,9,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155200 : Forces 13 101 11 [2,1,0,6,0,5,10,8,9,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294722414834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step155201 : Forces 13 101 11 [2,1,0,6,0,5,0,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91845 : Forces 13 101 10 [2,1,0,6,0,5,0,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step155197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155198⟩, True.intro⟩, step155199⟩, True.intro⟩, step155200⟩, True.intro⟩, True.intro⟩, step155201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155202 : Forces 13 101 11 [2,1,0,6,0,5,0,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155203 : Forces 13 101 11 [2,1,10,6,0,5,0,8,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155204 : Forces 13 101 11 [2,1,0,6,10,5,0,8,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step332581 : Forces 13 101 13 [2,1,0,6,0,5,10,8,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332582 : Forces 13 101 13 [2,1,12,6,0,5,10,8,0,9,7,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step332583 : Forces 13 101 13 [2,1,0,6,12,5,10,8,0,9,7,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step332584 : Forces 13 101 13 [2,1,0,6,0,5,10,8,12,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step237098 : Forces 13 101 12 [2,1,0,6,0,5,10,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step332581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332582⟩, True.intro⟩, step332583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155205 : Forces 13 101 11 [2,1,0,6,0,5,10,8,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237098
  decide +kernel

theorem step155206 : Forces 13 101 11 [2,1,0,6,0,5,0,8,10,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step91846 : Forces 13 101 10 [2,1,0,6,0,5,0,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step155202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155203⟩, True.intro⟩, step155204⟩, True.intro⟩, step155205⟩, True.intro⟩, step155206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44560 : Forces 13 101 9 [2,1,0,6,0,5,0,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step91841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91842⟩, True.intro⟩, step91843⟩, True.intro⟩, step91844⟩, True.intro⟩, step91845⟩, step91846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91847 : Forces 13 101 10 [2,1,0,6,0,5,0,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91848 : Forces 13 101 10 [2,1,9,6,0,5,0,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step91849 : Forces 13 101 10 [2,1,0,6,9,5,0,0,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839439c834618830c2),(834,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step91850 : Forces 13 101 10 [2,1,0,6,0,5,9,0,8,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155207 : Forces 13 101 11 [2,1,0,6,0,5,0,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155208 : Forces 13 101 11 [2,1,10,6,0,5,0,9,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155209 : Forces 13 101 11 [2,1,0,6,10,5,0,9,8,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155210 : Forces 13 101 11 [2,1,0,6,0,5,10,9,8,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294722414834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step155211 : Forces 13 101 11 [2,1,0,6,0,5,0,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91851 : Forces 13 101 10 [2,1,0,6,0,5,0,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step155207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155208⟩, True.intro⟩, step155209⟩, True.intro⟩, step155210⟩, True.intro⟩, True.intro⟩, step155211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91852 : Forces 13 101 10 [2,1,0,6,0,5,0,0,8,9,7,4] [] Required := by
  refine priced 10002 [(385,p 0x65524e622394834618828c2),(192,p 0x5d320e61e394824418820c2),(385,p 0x55320e61e394824418820c2),(192,p 0x55320e61e314824418820c2),(192,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step44561 : Forces 13 101 9 [2,1,0,6,0,5,0,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step91847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91848⟩, True.intro⟩, step91849⟩, True.intro⟩, step91850⟩, step91851⟩, True.intro⟩, step91852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91853 : Forces 13 101 10 [2,1,0,6,0,5,0,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91854 : Forces 13 101 10 [2,1,9,6,0,5,0,0,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step91855 : Forces 13 101 10 [2,1,0,6,9,5,0,0,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155212 : Forces 13 101 11 [2,1,0,6,0,5,9,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155213 : Forces 13 101 11 [2,1,10,6,0,5,9,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155214 : Forces 13 101 11 [2,1,0,6,10,5,9,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155215 : Forces 13 101 11 [2,1,0,6,0,5,9,10,0,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155216 : Forces 13 101 11 [2,1,0,6,0,5,9,0,10,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91856 : Forces 13 101 10 [2,1,0,6,0,5,9,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step155212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155213⟩, True.intro⟩, step155214⟩, True.intro⟩, True.intro⟩, step155215⟩, step155216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155217 : Forces 13 101 11 [2,1,0,6,0,5,0,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155218 : Forces 13 101 11 [2,1,10,6,0,5,0,9,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155219 : Forces 13 101 11 [2,1,0,6,10,5,0,9,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155220 : Forces 13 101 11 [2,1,0,6,0,5,10,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155221 : Forces 13 101 11 [2,1,0,6,0,5,0,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91857 : Forces 13 101 10 [2,1,0,6,0,5,0,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step155217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155218⟩, True.intro⟩, step155219⟩, True.intro⟩, step155220⟩, True.intro⟩, step155221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91858 : Forces 13 101 10 [2,1,0,6,0,5,0,0,9,8,7,4] [] Required := by
  refine priced 10002 [(385,p 0x65524e622394834618828c2),(192,p 0x5d320e61e394824418820c2),(385,p 0x55320e61e394824418820c2),(192,p 0x55320e61e314824418820c2),(192,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step44562 : Forces 13 101 9 [2,1,0,6,0,5,0,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step91853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91854⟩, True.intro⟩, step91855⟩, True.intro⟩, step91856⟩, step91857⟩, step91858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19799 : Forces 13 101 8 [2,1,0,6,0,5,0,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step44556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44557⟩, True.intro⟩, step44558⟩, True.intro⟩, step44559⟩, step44560⟩, step44561⟩, step44562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8995 : Forces 13 101 7 [2,1,0,6,0,5,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19793⟩, True.intro⟩, step19794⟩, True.intro⟩, step19795⟩, step19796⟩, step19797⟩, step19798⟩, step19799⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89674 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89675 : Forces 17 181 15 [1,3,14,0,12,0,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1294863182108)] ?_
  decide +kernel

theorem step89676 : Forces 17 181 15 [1,3,0,14,12,0,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x430b662d464b4a0524e4c831439882c518828c2),(370,p 0x430b662d45ca4a0524e44831439882c518828c2),(370,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step112181 : Forces 17 181 16 [1,3,0,0,12,14,9,10,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step112182 : Forces 17 181 16 [1,3,15,0,12,14,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step112183 : Forces 17 181 16 [1,3,0,15,12,14,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10c309ab519312816938a4984a4a34618830c2),(1,p 0x430b262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step112184 : Forces 17 181 16 [1,3,0,0,12,14,9,10,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112185 : Forces 17 181 16 [1,3,0,0,12,14,9,10,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112186 : Forces 17 181 16 [1,3,0,0,12,14,9,10,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0d61b316a2e5a50292712930f2c518828c2),(2,p 0x84f6b0c98b517292814938d24418820c2),(1,p 0x1ad6972d6a1294891c318818c2)] ?_
  decide +kernel

theorem step112187 : Forces 17 181 16 [1,3,0,0,12,14,9,10,0,8,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89677 : Forces 17 181 15 [1,3,0,0,12,14,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112182⟩, step112183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112184⟩, True.intro⟩, step112185⟩, step112186⟩, step112187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89678 : Forces 17 181 15 [1,3,0,0,12,0,9,10,14,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(870,p 0x2185b316a18b48b5a0990628f2c518828c2),(144,p 0x10bac98b50b5a488e628b24418820c2),(145,p 0x10b6c96b50b5a478e628b1c318818c2),(290,p 0x7595cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step112188 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112189 : Forces 17 181 16 [1,3,15,0,12,0,9,10,0,8,14,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step112190 : Forces 17 181 16 [1,3,0,15,12,0,9,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c63145cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step141839 : Forces 17 181 17 [1,3,0,0,12,15,9,10,0,8,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step141840 : Forces 17 181 17 [1,3,16,0,12,15,9,10,0,8,14,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step141841 : Forces 17 181 17 [1,3,0,16,12,15,9,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step141842 : Forces 17 181 17 [1,3,0,0,12,15,9,10,16,8,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step165029 : Forces 17 181 18 [1,3,0,0,12,15,9,10,0,8,14,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165030 : Forces 17 181 18 [1,3,17,0,12,15,9,10,0,8,14,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step174883 : Forces 17 181 19 [1,3,0,17,12,15,9,10,0,8,14,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174884 : Forces 17 181 19 [1,3,18,17,12,15,9,10,0,8,14,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 38 ?_
  decide +kernel

theorem step174885 : Forces 17 181 19 [1,3,0,17,12,15,9,10,18,8,14,16,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step174886 : Forces 17 181 19 [1,3,0,17,12,15,9,10,0,8,14,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step165031 : Forces 17 181 18 [1,3,0,17,12,15,9,10,0,8,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165032 : Forces 17 181 18 [1,3,0,0,12,15,9,10,17,8,14,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step165033 : Forces 17 181 18 [1,3,0,0,12,15,9,10,0,8,14,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step141843 : Forces 17 181 17 [1,3,0,0,12,15,9,10,0,8,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165030⟩, step165031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141844 : Forces 17 181 17 [1,3,0,0,12,15,9,10,0,8,14,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112191 : Forces 17 181 16 [1,3,0,0,12,15,9,10,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141840⟩, step141841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141842⟩, True.intro⟩, True.intro⟩, step141843⟩, step141844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112192 : Forces 17 181 16 [1,3,0,0,12,0,9,10,15,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141845 : Forces 17 181 17 [1,3,0,0,12,0,9,10,0,8,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141846 : Forces 17 181 17 [1,3,16,0,12,0,9,10,0,8,14,15,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step165034 : Forces 17 181 18 [1,3,0,16,12,0,9,10,0,8,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165035 : Forces 17 181 18 [1,3,17,16,12,0,9,10,0,8,14,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step165036 : Forces 17 181 18 [1,3,0,16,12,17,9,10,0,8,14,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step165037 : Forces 17 181 18 [1,3,0,16,12,0,9,10,17,8,14,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b564c831439882c518828c2)] ?_
  decide +kernel

theorem step165038 : Forces 17 181 18 [1,3,0,16,12,0,9,10,0,8,14,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step141847 : Forces 17 181 17 [1,3,0,16,12,0,9,10,0,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step165034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165035⟩, True.intro⟩, True.intro⟩, step165036⟩, True.intro⟩, True.intro⟩, step165037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141848 : Forces 17 181 17 [1,3,0,0,12,16,9,10,0,8,14,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step141849 : Forces 17 181 17 [1,3,0,0,12,0,9,10,16,8,14,15,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10a0d60e6ac990628f2c518828c2),(527,p 0x10a0d60d6ac990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step141850 : Forces 17 181 17 [1,3,0,0,12,0,9,10,0,8,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112193 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141846⟩, step141847⟩, True.intro⟩, step141848⟩, True.intro⟩, True.intro⟩, step141849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112194 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,8,14,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89679 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112189⟩, step112190⟩, True.intro⟩, step112191⟩, True.intro⟩, True.intro⟩, step112192⟩, True.intro⟩, True.intro⟩, step112193⟩, step112194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112195 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112196 : Forces 17 181 16 [1,3,15,0,12,0,9,10,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step112197 : Forces 17 181 16 [1,3,0,15,12,0,9,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d45cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step141851 : Forces 17 181 17 [1,3,0,0,12,15,9,10,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141852 : Forces 17 181 17 [1,3,16,0,12,15,9,10,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step141853 : Forces 17 181 17 [1,3,0,16,12,15,9,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step141854 : Forces 17 181 17 [1,3,0,0,12,15,9,10,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141855 : Forces 17 181 17 [1,3,0,0,12,15,9,10,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141856 : Forces 17 181 17 [1,3,0,0,12,15,9,10,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112198 : Forces 17 181 16 [1,3,0,0,12,15,9,10,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141852⟩, step141853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141854⟩, True.intro⟩, step141855⟩, True.intro⟩, step141856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112199 : Forces 17 181 16 [1,3,0,0,12,0,9,10,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step141857 : Forces 17 181 17 [1,3,0,0,12,0,9,10,0,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141858 : Forces 17 181 17 [1,3,16,0,12,0,9,10,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step141859 : Forces 17 181 17 [1,3,0,16,12,0,9,10,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(370,p 0x8506b06b565ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141860 : Forces 17 181 17 [1,3,0,0,12,16,9,10,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step141861 : Forces 17 181 17 [1,3,0,0,12,0,9,10,16,8,15,14,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10a0d60e6ac990628f2c518828c2),(527,p 0x10a0d60d6ac990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step141862 : Forces 17 181 17 [1,3,0,0,12,0,9,10,0,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112200 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141858⟩, step141859⟩, True.intro⟩, step141860⟩, True.intro⟩, True.intro⟩, step141861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112201 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98940b49ca92628f34618830c2),(51,p 0x84d5a8c96940b49ca90628f34618830c2),(100,p 0x7cc5a8c96940b49c990628f34518828c2),(244,p 0x74c5a8c96940a49c990628f34518828c2),(99,p 0x74c5a8c96940a49c990628f2c518828c2),(300,p 0x64c5a8b94940949c88e628d24418820c2),(191,p 0x325ad45494a078c628b24318818c2),(4,p 0x325ad45494a078c628b1c318818c2),(4,p 0xc96b50a4a478c628b1c318818c2),(144,p 0xc96b50a4a478c62891c318818c2),(78,p 0x5ad625290c63091c318818c2),(27,p 0xb5ac4a5218c61218c6)] ?_
  decide +kernel

theorem step89680 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112196⟩, step112197⟩, True.intro⟩, step112198⟩, True.intro⟩, True.intro⟩, step112199⟩, True.intro⟩, step112200⟩, True.intro⟩, step112201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89681 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 10001 [(102,p 0x2184e5a8c96940b49ca92629134518828c2),(609,p 0x2174d5a8c96940a49c990628f34518828c2),(101,p 0x2174d5a8c96940a49c990628f2c518828c2),(102,p 0xcb25ad45494a078c628b1c318818c2),(304,p 0xcae5ad45494a078c628b1c318818c2),(102,p 0x32b96b50a4a478c62891c318818c2),(152,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step71588 : Forces 17 181 14 [1,3,0,0,12,0,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89675⟩, step89676⟩, True.intro⟩, step89677⟩, True.intro⟩, True.intro⟩, step89678⟩, True.intro⟩, step89679⟩, step89680⟩, step89681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53309 : Forces 17 181 13 [1,3,0,0,12,0,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71588
  decide +kernel

theorem step53310 : Forces 17 181 13 [1,3,0,0,0,12,9,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(104,p 0x8618505a8c98940c49c5a4c5513c718838c2),(104,p 0x86184f5a8c98940b49c524c4d134618830c2),(625,p 0x42fb262d45ca4a0524e44d24418820c2),(313,p 0x42eb262d45ca4a04a4e3cd24418820c2),(521,p 0x6d95cb5a84a522c91c318818c2),(625,p 0x192d6b162108)] ?_
  decide +kernel

theorem step53311 : Forces 17 181 13 [1,3,0,0,0,0,9,10,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(145,p 0x86184e5a862d2316816b3955512c518828c2),(145,p 0x430ba62d4316916b4154cf24418820c2),(1304,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step89682 : Forces 17 181 15 [1,3,0,0,0,0,9,10,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step89683 : Forces 17 181 15 [1,3,14,0,0,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step112202 : Forces 17 181 16 [1,3,0,14,0,0,9,10,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112203 : Forces 17 181 16 [1,3,15,14,0,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step141863 : Forces 17 181 17 [1,3,0,14,15,0,9,10,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141864 : Forces 17 181 17 [1,3,16,14,15,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165039 : Forces 17 181 18 [1,3,0,14,15,16,9,10,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165040 : Forces 17 181 18 [1,3,17,14,15,16,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165041 : Forces 17 181 18 [1,3,0,14,15,16,9,10,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165042 : Forces 17 181 18 [1,3,0,14,15,16,9,10,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step165043 : Forces 17 181 18 [1,3,0,14,15,16,9,10,0,8,12,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step141865 : Forces 17 181 17 [1,3,0,14,15,16,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165041⟩, True.intro⟩, True.intro⟩, step165042⟩, step165043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141866 : Forces 17 181 17 [1,3,0,14,15,0,9,10,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x859318b1e398a24418820c2),(303,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step165044 : Forces 17 181 18 [1,3,0,14,15,0,9,10,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165045 : Forces 17 181 18 [1,3,17,14,15,0,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165046 : Forces 17 181 18 [1,3,0,14,15,17,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step165047 : Forces 17 181 18 [1,3,0,14,15,0,9,10,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step165048 : Forces 17 181 18 [1,3,0,14,15,0,9,10,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141867 : Forces 17 181 17 [1,3,0,14,15,0,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165045⟩, True.intro⟩, True.intro⟩, step165046⟩, True.intro⟩, True.intro⟩, step165047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141868 : Forces 17 181 17 [1,3,0,14,15,0,9,10,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112204 : Forces 17 181 16 [1,3,0,14,15,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141864⟩, True.intro⟩, True.intro⟩, step141865⟩, True.intro⟩, True.intro⟩, step141866⟩, True.intro⟩, True.intro⟩, step141867⟩, step141868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141869 : Forces 17 181 17 [1,3,0,14,0,15,9,10,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step141870 : Forces 17 181 17 [1,3,16,14,0,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165049 : Forces 17 181 18 [1,3,0,14,16,15,9,10,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165050 : Forces 17 181 18 [1,3,17,14,16,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165051 : Forces 17 181 18 [1,3,0,14,16,15,9,10,17,8,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step174887 : Forces 17 181 19 [1,3,0,14,16,15,9,10,0,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174888 : Forces 17 181 19 [1,3,18,14,16,15,9,10,0,8,12,17,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a52)] ?_
  decide +kernel

theorem step174889 : Forces 17 181 19 [1,3,0,14,16,15,9,10,18,8,12,17,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step174890 : Forces 17 181 19 [1,3,0,14,16,15,9,10,0,8,12,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165052 : Forces 17 181 18 [1,3,0,14,16,15,9,10,0,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165053 : Forces 17 181 18 [1,3,0,14,16,15,9,10,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141871 : Forces 17 181 17 [1,3,0,14,16,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165051⟩, True.intro⟩, True.intro⟩, step165052⟩, step165053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141872 : Forces 17 181 17 [1,3,0,14,0,15,9,10,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141873 : Forces 17 181 17 [1,3,0,14,0,15,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step141874 : Forces 17 181 17 [1,3,0,14,0,15,9,10,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c731464b4a05a4e25262239482c518828c2),(714,p 0x366316318a2e525025271e294824418820c2),(477,p 0x18c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step112205 : Forces 17 181 16 [1,3,0,14,0,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141870⟩, True.intro⟩, step141871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141872⟩, True.intro⟩, True.intro⟩, step141873⟩, step141874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112206 : Forces 17 181 16 [1,3,0,14,0,0,9,10,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 10001 [(222,p 0x8613d8b1ac50c6249a239482c518828c2),(445,p 0x861358b18c50c6249a239482c518828c2),(333,p 0x42d98c58c62889e314824418820c2),(333,p 0x42d98c58c62889a294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112207 : Forces 17 181 16 [1,3,0,14,0,0,9,10,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac1ed58d6a8c96940b49c9a239482c518828c2),(555,p 0x84d6b0b94940949c89e294824418820c2),(556,p 0x6b5a25291a294a1c318818c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step112208 : Forces 17 181 16 [1,3,0,14,0,0,9,10,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a5234529418c6)] ?_
  decide +kernel

theorem step89684 : Forces 17 181 15 [1,3,0,14,0,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112203⟩, True.intro⟩, step112204⟩, step112205⟩, True.intro⟩, True.intro⟩, step112206⟩, True.intro⟩, True.intro⟩, step112207⟩, step112208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112209 : Forces 17 181 16 [1,3,0,0,14,0,9,10,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112210 : Forces 17 181 16 [1,3,15,0,14,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step141875 : Forces 17 181 17 [1,3,0,15,14,0,9,10,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141876 : Forces 17 181 17 [1,3,16,15,14,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165054 : Forces 17 181 18 [1,3,0,15,14,16,9,10,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165055 : Forces 17 181 18 [1,3,17,15,14,16,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165056 : Forces 17 181 18 [1,3,0,15,14,16,9,10,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165057 : Forces 17 181 18 [1,3,0,15,14,16,9,10,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step165058 : Forces 17 181 18 [1,3,0,15,14,16,9,10,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141877 : Forces 17 181 17 [1,3,0,15,14,16,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165056⟩, True.intro⟩, True.intro⟩, step165057⟩, step165058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141878 : Forces 17 181 17 [1,3,0,15,14,0,9,10,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x859318b1e398a24418820c2),(303,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step165059 : Forces 17 181 18 [1,3,0,15,14,0,9,10,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165060 : Forces 17 181 18 [1,3,17,15,14,0,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step165061 : Forces 17 181 18 [1,3,0,15,14,17,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step165062 : Forces 17 181 18 [1,3,0,15,14,0,9,10,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step165063 : Forces 17 181 18 [1,3,0,15,14,0,9,10,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141879 : Forces 17 181 17 [1,3,0,15,14,0,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165060⟩, True.intro⟩, True.intro⟩, step165061⟩, True.intro⟩, True.intro⟩, step165062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141880 : Forces 17 181 17 [1,3,0,15,14,0,9,10,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112211 : Forces 17 181 16 [1,3,0,15,14,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141876⟩, True.intro⟩, True.intro⟩, step141877⟩, True.intro⟩, True.intro⟩, step141878⟩, True.intro⟩, True.intro⟩, step141879⟩, step141880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141881 : Forces 17 181 17 [1,3,0,0,14,15,9,10,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step141882 : Forces 17 181 17 [1,3,16,0,14,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165064 : Forces 17 181 18 [1,3,0,16,14,15,9,10,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165065 : Forces 17 181 18 [1,3,17,16,14,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165066 : Forces 17 181 18 [1,3,0,16,14,15,9,10,17,8,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step165067 : Forces 17 181 18 [1,3,0,16,14,15,9,10,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step165068 : Forces 17 181 18 [1,3,0,16,14,15,9,10,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141883 : Forces 17 181 17 [1,3,0,16,14,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165066⟩, True.intro⟩, True.intro⟩, step165067⟩, step165068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141884 : Forces 17 181 17 [1,3,0,0,14,15,9,10,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141885 : Forces 17 181 17 [1,3,0,0,14,15,9,10,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 9999 [(377,p 0x10a0d6106ac835464c4a0624e2d261492913c618830c2),(189,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(943,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step141886 : Forces 17 181 17 [1,3,0,0,14,15,9,10,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112212 : Forces 17 181 16 [1,3,0,0,14,15,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141882⟩, step141883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141884⟩, True.intro⟩, True.intro⟩, step141885⟩, step141886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112213 : Forces 17 181 16 [1,3,0,0,14,0,9,10,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step112214 : Forces 17 181 16 [1,3,0,0,14,0,9,10,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(345,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(345,p 0x2141ac1cd58d6a8c96940b49c990628f2c518828c2),(689,p 0x6b5a25290c63091c318818c2),(690,p 0x4a5218c61218c6),(345,p 0x63182108)] ?_
  decide +kernel

theorem step112215 : Forces 17 181 16 [1,3,0,0,14,0,9,10,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89685 : Forces 17 181 15 [1,3,0,0,14,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112210⟩, step112211⟩, True.intro⟩, step112212⟩, True.intro⟩, True.intro⟩, step112213⟩, True.intro⟩, True.intro⟩, step112214⟩, step112215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89686 : Forces 17 181 15 [1,3,0,0,0,14,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x430a0c590628c98940b49c524c4d134618830c2),(741,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(370,p 0x6cc6304a522c91c318818c2),(371,p 0x318c162108),(370,p 0x162108)] ?_
  decide +kernel

theorem step89687 : Forces 17 181 15 [1,3,0,0,0,0,9,10,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 34 [(1,p 0x2185062c6b14318918c4154cf34618830c2),(1,p 0x10c27316358a18c49344f34518828c2),(2,p 0x85b318b18c5113cb24418820c2)] ?_
  decide +kernel

theorem step89688 : Forces 17 181 15 [1,3,0,0,0,0,9,10,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x4283583dab1ad5192d2816939344f2c518828c2),(769,p 0x35ad12948f2c91c318818c2),(770,p 0x25291a59218c6),(769,p 0x6962108)] ?_
  decide +kernel

theorem step89689 : Forces 17 181 15 [1,3,0,0,0,0,9,10,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71589 : Forces 17 181 14 [1,3,0,0,0,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89683⟩, step89684⟩, step89685⟩, step89686⟩, True.intro⟩, True.intro⟩, step89687⟩, True.intro⟩, True.intro⟩, step89688⟩, step89689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53312 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71589
  decide +kernel

end Pure17L181
